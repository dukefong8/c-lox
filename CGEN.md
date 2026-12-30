# cgen: AST→C backend (full Lox including OOP)

Decision: compile all of Lox (`Class`/`Get`/`Set`/`This`/`Super`, methods,
initializers, and inheritance included) to standalone C via four
single-task passes over arena-allocated IR, reusing the `Value`/`Obj`
runtime. `cgen.c` remains an independent AST→C backend: OOP lives in its
own IR nodes and runtime helpers, not routed through the bytecode VM.
Scope: both AST→C implementations have full parity, including OOP:
`cgen.c` (`./main --emit-c`) and `goose/cgen.goose` (`goose/lox --emit-c`)
pass the same 246-test Cgen suite, limits, and traceback expectations. The
Goose bytecode VM (`goose/lox`) also has full OOP and passes the language
suite.

## Pass contracts (validated by prototype, then implemented)

- `check-core`: `L_src` → `L_core` or error. Rejects top-level `return`;
  checks `this`/`super` class context and forbids returning a value from an
  initializer (while nested functions inside an initializer may return
  normally). (`for` never arrives: the parser already desugars it to
  `Block`/`While`.)
- `resolve-scopes`: `L_core` → `L_res`. Every binding becomes
  `_lox_<name>_<uid>`. Top-level variable and function names are predeclared
  into one shared script-global slot per name, so forward references,
  initializer redefinitions, and function redefinitions all use the same
  runtime-checked global. Same-scope duplicates in local scopes and
  self-initializers are compile errors, mirroring the VM; capture analysis
  marks every non-global uid used outside its declaring function. Each
  method gets a fresh synthetic `this` binding declared in the method's
  function frame; a subclass also gets a synthetic `super` binding declared
  in the class's enclosing frame and captured by methods/closures that use
  `super`. Nested classes shadow the enclosing `this`/`super`.
- `lower-logical`: `L_res` → `L_flat`. Expression lowering returns
  `[preStmts, expr]`; RHS pre-statements land *inside* the branch; `and` enters
  on a bare temp, `or` on `!temp`; branches normalize to `Block`s. Call
  args lower left-to-right (callee first), spilling effectful values and
  pure values needed before later effects or pre-statements; binary
  operands are spilled the same way. `Get`/`Set`/invoke/`super` nodes lower
  with the same left-to-right spilling, and `Set` evaluates its object
  before its value. Function bodies, method bodies, and class superclass
  expressions recurse.
- `emit-c`: `L_flat` → C text streamed to the output file (no retained
  output buffer). Every Lox function/method becomes a file-scope C function
  `(ObjCFun* self, Value receiver, Value* args, int argCount, int callLine)`
  plus an `ObjCFun` value (new `OBJ_CFUN` runtime type for identity,
  `<fn name>` printing and pointer equality). Captured variables live in
  `LoxCell` heap cells shared by pointer (one cell per declaration
  execution, so loop-body closures stay per-iteration); upvalue chains form
  through ancestor envs. Methods are CFuns registered in the class method
  table with their upvalues wired from cells; `this` initializes from the
  receiver (heap-boxed when captured), and initializers implicitly return
  the receiver. A subclass's `super` value is captured in a cell at class
  definition time, so later superclass variable reassignment cannot change
  `super`; fields and methods follow VM lookup/precedence through runtime
  helpers (`lox_class`, `lox_inherit`, `lox_method`, `lox_get_property`,
  `lox_set_property`, `lox_invoke`, `lox_super_get`, `lox_super_invoke`).
  Bound methods are `ObjCFun` copies carrying the receiver and copied
  upvalue pointers. Script globals carry `defined` flags checked on
  read/assign, matching the VM's `OP_GET`/`OP_SET_GLOBAL` failures even for
  forward references. Calls go through `lox_call` (arity errors and
  can-only-call with VM-identical messages) with a 64-frame call stack
  (script frame plus 63 calls) that reports `Stack overflow.` and prints the
  same `[line N] in foo()` / `in script` crash trace frames as the VM; `clock`
  is a predefined global holding the shared native object. Temp-numbering
  pre-pass; truthiness wrapping only in `If`/`While` (`if (!lox_is_falsey(…))`);
  runtime failures carry token lines and exit 70 with VM-identical messages
  and tracebacks.

## Settled questions

- Goose `--emit-c` emits C that includes `loxrt.h` and links the shared
  runtime (`loxrt.c` plus the C VM objects), just like legacy `cgen.c`. There
  is no embedded standalone runtime fork: Value/object/cell semantics and
  error behavior live in one place. Compiled generated C needs `-I` pointing
  at the c-lox checkout and the runtime objects; regression tests compile
  emitted C with `-Wall -Wextra -Werror` and link the runtime sources.
- C argument evaluation order is unspecified, so effectful operands, and
  pure operands followed by effects or pre-statements, are spilled to temps
  left-to-right in `lower-logical` (`RBinary`/`RCall`). Proven by
  differential runs against `./main`.
- String literals live on the VM heap via `copyString`, freed by `lox_free`.
- Short-circuit laziness survives lowering both polarities (`[false,0]`,
  `[true,0]` with the RHS never running).
- Generated C never triggers the mark-sweep collector (`vm.nextGC = SIZE_MAX`
  in `lox_init`): every live `Value` sits in C locals, C globals or malloc'd
  `LoxCell`s, none of which the collector traces. Allocations are still
  freed by `lox_free` at exit; collection is unobservable except timing.
- The compiler side (source text, parse AST and cgen IR) uses one mmap-backed
  bump arena (`mmap_arena.h`, `OOM_COMMIT`) per run: a fixed virtual range
  (`clox_arena_reserve()`, capped at 64 GiB and clamped to half of a finite
  `RLIMIT_AS`) is reserved once and pages are committed on demand, so no arena
  is sized from an input's length. The VM runtime (objects,
  strings, chunks, tables) and `LoxCell`s keep using `malloc`/`realloc`/`free`,
  so the interpreter retains the book's normal mark-sweep reclamation. The
  compiler treats `Arena` as an abstract type: it allocates with `New`,
  scopes temporary work with `ScopedTo(arena, scratch)`, and never reads its
  fields.
- Transitive captures need no runtime chain walk: each function's env is
  computed from whole-subtree uses, so ancestor frames re-export cells their
  nested closures close over.

## Verification bar

`python3 run_cgen_suite.py --jobs 8` (C emitter, default `./main`) and
`python3 run_cgen_suite.py --jobs 8 --emitter goose/lox`: emit C for the
Crafting Interpreters suite, compile every generated file with
`cc -std=c11 -Wall -Wextra -Werror`, link the shared runtime objects, and
run it against the suite expectations: 246 passed, 0 failed for both
emitters. The Cgen
backend enforces the same bytecode limits with the VM's exact diagnostics and
tokens: 256 constants per chunk (`test/limit/{no_reuse_constants,
too_many_constants}.lox`), 256 local slots including slot 0
(`too_many_locals.lox`), 256 upvalues (`too_many_upvalues.lox`), and the
16-bit loop-body offset (`loop_too_large.lox`). `test/limit/stack_overflow.lox`
matches the VM's 64-frame limit and traceback. Undefined names lower to a
`lox_undefined` runtime abort (message + exit 70), matching the VM's
`OP_GET`/`OP_SET_GLOBAL` failure even when unreachable.

`CC=ftlc make -B test` builds the C VM binary and Goose binary and runs
`run_lox_suite.py` over the full suite: both `main` and `goose/lox` report
246 passed, 0 failed, 8 skipped.

## Arena list pattern

Every `Slice` is a movable descriptor. Parser and IR lists are allocated with
`New(arena, XxxList)` and stored/passed as `XxxList*`; there are no
descriptor-value locals or `ListElem` aliases. Lists are read by index
(`list->data[i]`), while stable references to AST/IR nodes are arena-allocated
`Expr*`/`Stmt*`/`RExpr*` objects, never pointers into a list's backing block.

Lists whose final size is known are `Reserve`d up front (`resolve_list`,
`lower_body`, `append_list`, uid/use tables via a declaration pre-count): node allocations between pushes would otherwise force every
geometric regrowth to relocate and orphan its backing (~2x garbage pinned
until the arena is released).

## RSS discipline (peak < 512 MB on million-statement inputs)

- `emit-c` streams: the driver (`cgen_write_c`) writes top-level statements,
  function bodies, and nested control-flow blocks/branches straight to the
  output file under `ScopedTo` temporary arenas, so generated text never
  accumulates in the long-lived arena. All checking passes run before the
  first byte is written, so a failed check/resolve/lower still writes
  nothing.
- The source text, AST, and cgen IR share one arena, reset between inputs.
  Peak RSS is the high-water of the largest single input's full compile, not
  the sum across files.
- `--emit-c` accepts several paths in one run. Each program is written next
  to its source as `<name>.c`; the same arena is reset before each input and
  released after the last one.
- A `ScopedTo` child bumps a temporary cursor over the parent's unused space
  and leaves the parent watermark fixed; under `OOM_COMMIT` its exit
  decommits any pages the child committed above the parent's committed end.
  The emitter streams nested blocks/branches directly to the file and uses
  scoped arenas only for per-expression/per-plain-statement temporaries, so a
  large loop/block body does not assemble in memory. `arena_release` `munmap`s
  the whole reservation at the end, so RSS tracks the high-water live set
  instead of cumulative allocation.

## Pointers

- Implementation: `cgen.h`, `cgen.c`, `loxrt.h`, `loxrt.c`, `main.c --emit-c`.
- Verification runners: `run_lox_suite.py` (VM/Goose) and
  `run_cgen_suite.py` (emitted C compile + run).
- Throwaway prototypes (primary sources, capture to a branch per skill rule):
  C spike in `/tmp/opencode/cspike/` (`run.sh` reproduces), pass-pipeline demo
  `cgen-pipeline.proto.html` (double-click; module checks via
  `/tmp/opencode/proto_check.js`, shell via `/tmp/opencode/proto_shell_test.js`).
- Grammar: `book/appendix-i.md` in `craftinginterpreters`; suite runner this
  record's bar mirrors: `tool/bin/test.dart` (language=c).
