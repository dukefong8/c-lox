#!/usr/bin/env python3
import os
import stat
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LOX = ROOT / "goose" / "lox"
C_EMITTER = ROOT / "main"
MODERN_C_INCLUDE = ROOT.parent / "ModernC" / "include"
RUNTIME_SRCS = [
    "loxrt.c",
    "memory.c",
    "object.c",
    "table.c",
    "value.c",
    "chunk.c",
    "debug.c",
    "vm.c",
    "compiler.c",
    "scanner.c",
]
RUNTIME_OBJS = []


def run(cmd, timeout=20):
    return subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)


def prepare_runtime(tmp):
    runtime_dir = tmp / "runtime"
    runtime_dir.mkdir()
    for src in RUNTIME_SRCS:
        obj = runtime_dir / f"{Path(src).stem}.o"
        cp = run(
            ["cc", "-std=gnu11", "-w",
             "-I", str(ROOT), "-I", str(MODERN_C_INCLUDE),
             "-c", str(ROOT / src), "-o", str(obj)],
            timeout=60,
        )
        if cp.returncode != 0:
            raise AssertionError(f"runtime compile failed for {src}:\n{cp.stdout}\n{cp.stderr}")
        RUNTIME_OBJS.append(obj)


def compile_emitted(gen_c, out_bin):
    obj = out_bin.with_suffix(".o")
    cp = run(
        ["cc", "-std=c11", "-Wall", "-Wextra", "-Werror",
         "-I", str(ROOT), "-c", str(gen_c), "-o", str(obj)],
        timeout=30,
    )
    if cp.returncode != 0:
        raise AssertionError(f"cc failed for {gen_c}:\n{cp.stdout}\n{cp.stderr}")
    cp = run(
        ["cc", str(obj)] + [str(o) for o in RUNTIME_OBJS] + ["-o", str(out_bin)],
        timeout=30,
    )
    if cp.returncode != 0:
        raise AssertionError(f"linking runtime failed for {gen_c}:\n{cp.stdout}\n{cp.stderr}")


def emit_run(tmp, name, label, emitter, src):
    edir = tmp / f"{name}_{label}"
    edir.mkdir()
    path = edir / f"{name}.lox"
    path.write_text(src)
    emit = run([str(emitter), "--emit-c", str(path)])
    assert emit.returncode == 0, f"emit {name} [{label}]: {emit.stderr}"
    cpath = edir / f"{name}.c"
    cbin = edir / f"{name}.bin"
    compile_emitted(cpath, cbin)
    return run([str(cbin)])


def check(tmp, name, src, expected):
    path = tmp / f"{name}.lox"
    path.write_text(src)
    vm = run([str(LOX), str(path)])
    assert (vm.returncode, vm.stdout, vm.stderr) == (0, expected, ""), f"VM {name}: {vm.returncode} {vm.stdout!r} {vm.stderr!r}"
    for label, emitter in (("goose", LOX), ("c", C_EMITTER)):
        cg = emit_run(tmp, name, label, emitter, src)
        assert (cg.returncode, cg.stdout, cg.stderr) == (0, expected, ""), f"C {name} [{label}]: {cg.returncode} {cg.stdout!r} {cg.stderr!r}"


def check_runtime_error(tmp, name, src, expected_stderr):
    path = tmp / f"{name}.lox"
    path.write_text(src)
    vm = run([str(LOX), str(path)])
    expected = (70, "", expected_stderr)
    assert (vm.returncode, vm.stdout, vm.stderr) == expected, f"VM {name}: {vm.returncode} {vm.stdout!r} {vm.stderr!r}"
    for label, emitter in (("goose", LOX), ("c", C_EMITTER)):
        cg = emit_run(tmp, name, label, emitter, src)
        assert (cg.returncode, cg.stdout, cg.stderr) == expected, f"C {name} [{label}]: {cg.returncode} {cg.stdout!r} {cg.stderr!r}"


def check_emit_error(tmp, name, src, expected_code, expected_stderr):
    path = tmp / f"{name}.lox"
    path.write_text(src)
    vm = run([str(LOX), str(path)])
    expected = (expected_code, "", expected_stderr)
    assert (vm.returncode, vm.stdout, vm.stderr) == expected, f"VM {name}: {vm.returncode} {vm.stdout!r} {vm.stderr!r}"
    for label, emitter in (("goose", LOX), ("c", C_EMITTER)):
        edir = tmp / f"{name}_{label}"
        edir.mkdir()
        lpath = edir / f"{name}.lox"
        lpath.write_text(src)
        emit = run([str(emitter), "--emit-c", str(lpath)])
        assert (emit.returncode, emit.stdout, emit.stderr) == expected, f"emit {name} [{label}]: {emit.returncode} {emit.stdout!r} {emit.stderr!r}"
        assert not lpath.with_suffix(".c").exists(), f"emit {name} [{label}] left a .c file"


def main():
    with tempfile.TemporaryDirectory(prefix="lox_reg_") as d:
        tmp = Path(d)
        prepare_runtime(tmp)

        # 1. %g rounding boundaries, midpoint ties, and subnormal safety.
        fmt_src = """print 9.999995;
print 999999.5;
print 9999995;
print 0.00009999995;
var x = 1; var i = 0;
while (i < 323) { x = x / 10; i = i + 1; }
print x;
print 500000500000;
print 500001500000;
print 500002500000;
var s = 0; var i = 0;
while (i < 1000000) { s = s + i + 1; i = i + 1; }
print s;
"""
        exp_fmt = "10\n1e+06\n1e+07\n0.0001\n9.88131e-324\n5e+11\n5.00002e+11\n5.00002e+11\n5e+11\n"
        path = tmp / "fmt.lox"
        path.write_text(fmt_src)
        r = run([str(LOX), str(path)], timeout=10)
        assert (r.returncode, r.stdout, r.stderr) == (0, exp_fmt, ""), (r.returncode, r.stdout, r.stderr)
        check(tmp, "fmt_tie", "print 500000500000;\nprint 500001500000;\nprint 500002500000;\n", "5e+11\n5.00002e+11\n5.00002e+11\n")

        # 2. Emit-C evaluation order.
        check(tmp, "eval", "var a = 1;\nfun f() { a = 10; return 2; }\nprint a + f();\n", "3\n")
        check(tmp, "callorder", "var k = 1;\nfun m(x, y) { return x + y; }\nfun mut() { k = 50; return 7; }\nprint m(k, mut());\n", "8\n")

        # 3. Forward global references.
        check(tmp, "fwd", "fun f() { return x; }\nvar x = 10;\nprint f();\n", "10\n")

        # 4. Top-level redefinitions.
        check(tmp, "redef", "fun f(){return 1;}\nprint f();\nfun f(){return 2;}\nprint f();\n", "1\n2\n")
        check(tmp, "redef2", "var f = 2;\nfun f(){ return 1; }\nprint f();\n", "1\n")

        # 5. OOP/codegen edge cases.
        check(tmp, "clock_class", "class clock {}\n", "")
        check(tmp, "clock_class_method", "class clock { m() { return 1; } }\n", "")
        check_runtime_error(
            tmp,
            "invoke_order",
            "undefinedReceiver.method(undefinedArg);\n",
            "Undefined variable 'undefinedReceiver'.\n[line 1] in script\n",
        )
        check_runtime_error(
            tmp,
            "call_order",
            "undefinedFun(undefinedArg);\n",
            "Undefined variable 'undefinedFun'.\n[line 1] in script\n",
        )
        check_runtime_error(
            tmp,
            "binary_order",
            "print undefinedA + undefinedB;\n",
            "Undefined variable 'undefinedA'.\n[line 1] in script\n",
        )
        check_runtime_error(
            tmp,
            "set_error_line",
            "var a = 1;\na.foo =\n  2;\n",
            "Only instances have fields.\n[line 3] in script\n",
        )
        body = " ".join(["nil;"] * 32762)
        check_emit_error(
            tmp,
            "for_jump_limit",
            f"for (; false; nil) {{ {body} }}\n",
            65,
            "[line 1] Error at '}': Too much code to jump over.\n",
        )
        body = " ".join(["nil;"] * 32764)
        check_emit_error(
            tmp,
            "for_loop_limit",
            f"for (; false; nil) {{ {body} }}\n",
            65,
            "[line 1] Error at '}': Loop body too large.\n",
        )

        # 6. Existing unreadable file diagnostic.
        unreadable = tmp / "unreadable.lox"
        unreadable.write_text("print 1;\n")
        os.chmod(unreadable, 0)
        try:
            r = run([str(LOX), str(unreadable)])
            if r.returncode != 0:
                assert r.returncode == 74, r.returncode
                assert f'Could not open file "{unreadable}".\n' == r.stderr, r.stderr
        finally:
            os.chmod(unreadable, stat.S_IRUSR | stat.S_IWUSR)

    print("regression tests passed")


if __name__ == "__main__":
    main()
