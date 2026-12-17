# cgen: AST→C backend (full Lox except OOP)

Decision: compile everything except classes (`Class`/`Get`/`Set`/`This`/
`Super` and methods) to standalone C via four single-task passes over
arena-allocated IR, reusing the `Value`/`Obj` runtime. OOP constructs fail
fast with `unsupported '…'` plus line.

## Pass contracts (validated by prototype, then implemented)

- `check-core`: `L_src` → `L_core` or error. Rejects `Class`/`Get`/`Set`/
  `Super`/`This`. (`for` never arrives: the parser already desugars it to
  `Block`/`While`.) `Return` is allowed only inside `fun` ("Can't return
  from top-level code.").
- `resolve-scopes`: `L_core` → `L_res`. Every binding becomes
  `_lox_<name>_<uid>`. Top-level variable and function names are predeclared
  into one shared script-global slot per name, so forward references,
  initializer redefinitions, and function redefinitions all use the same
  runtime-checked global. Same-scope duplicates in local scopes and
  self-initializers are compile errors, mirroring the VM; capture analysis
  marks every non-global uid used outside its declaring function.
- `lower-logical`: `L_res` → `L_flat`. Expression lowering returns
  `[preStmts, expr]`; RHS pre-statements land *inside* the branch; `and` enters
  on a bare temp, `or` on `!temp`; branches normalize to `Block`s. Call
  args lower left-to-right (callee first), spilling effectful values and
  pure values needed before later effects or pre-statements; binary
  operands are spilled the same way. Function bodies and `return` values
  recurse.
- `emit-c`: `L_flat` → C text streamed to the output file (no retained
  output buffer). Every Lox function becomes a file-scope C function plus
  an `ObjCFun` value (new `OBJ_CFUN` runtime type for identity,
  `<fn name>` printing and pointer equality). Captured variables live in
  `LoxCell` heap cells shared by pointer (one cell per declaration
  execution, so loop-body closures stay per-iteration); upvalue chains form
  through ancestor envs. Script globals carry `defined` flags checked on
  read/assign, matching the VM's `OP_GET`/`OP_SET_GLOBAL` failures even for
  forward references. Calls go through `lox_call` (arity errors and
  can-only-call with VM-identical messages); `clock` is a predefined global
  holding the shared native object. Temp-numbering pre-pass; truthiness
  wrapping only in `If`/`While` (`if (!lox_is_falsey(…))`); runtime failures
  carry token lines and exit 70 with VM-identical messages (single-frame
  traceback: `[line N] in script`).

## Settled questions

- Goose `--emit-c` emits a self-contained runtime (see `goose/cgen.goose`)
  so generated C compiles with only a C compiler and libc, with no `loxrt.h`
  or c-lox object files. The C implementation's `loxrt.h`/`loxrt.c` remains
  the shared runtime for legacy `cgen.c`. This is an accepted standalone fork:
  both runtimes keep matching Value/object/cell semantics and error behavior,
  and regression tests compile Goose-emitted C with `-Wall -Wextra -Werror`.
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

`python3 /tmp/opencode/cgen_runtests.py`: 240 files → 166 PASS, 74
out-of-scope (OOP only: classes/properties/setters, all rejected as
designed), zero crashes/miscompiles/`cc` failures, zero known divergences
(the old resolver gaps — same-scope redeclare and self-initializer — now
mirror the VM as compile errors). Undefined names lower to a `lox_undefined`
runtime abort (message + exit 70), matching the VM's `OP_GET`/`OP_SET_GLOBAL`
failure even when unreachable.

Standing VM-parity gate `python3 /tmp/opencode/parity_runtests.py`
(VM binary vs cgen binary, same programs): 113 PARITY, 126 both-reject
(exit 65 on both sides, OOP and syntax cases), 1 DIAG-DIFF
(`function/local_mutual_recursion`: identical message and exit 70, VM prints
the deeper call-stack traceback), zero behavior diffs either direction.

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
- Throwaway prototypes (primary sources, capture to a branch per skill rule):
  C spike in `/tmp/opencode/cspike/` (`run.sh` reproduces), pass-pipeline demo
  `cgen-pipeline.proto.html` (double-click; module checks via
  `/tmp/opencode/proto_check.js`, shell via `/tmp/opencode/proto_shell_test.js`).
- Grammar: `book/appendix-i.md` in `craftinginterpreters`; suite runner this
  record's bar mirrors: `tool/bin/test.dart` (language=c).
