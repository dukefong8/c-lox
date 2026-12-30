#!/usr/bin/env python3
"""Run the Crafting Interpreters suite through the cgen AST->C backend."""

import argparse
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from run_lox_suite import COMMON_SKIP_PREFIXES, Test

ROOT = Path(__file__).resolve().parent
CLOX = ROOT / "main"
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


def run(cmd, timeout=30):
    return subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)


def prepare_runtime(tmp):
    runtime_dir = tmp / "runtime"
    runtime_dir.mkdir()
    objects = []
    for src in RUNTIME_SRCS:
        obj = runtime_dir / f"{Path(src).stem}.o"
        cp = run(
            [
                "cc",
                "-std=gnu11",
                "-w",
                "-I",
                str(ROOT),
                "-I",
                str(MODERN_C_INCLUDE),
                "-c",
                str(ROOT / src),
                "-o",
                str(obj),
            ],
            timeout=120,
        )
        if cp.returncode != 0:
            raise RuntimeError(
                f"runtime compile failed for {src}:\n{cp.stdout}\n{cp.stderr}"
            )
        objects.append(obj)
    return objects


def compile_generated(cpath, out_bin, runtime_objs):
    obj = out_bin.with_suffix(".o")
    cp = run(
        [
            "cc",
            "-std=c11",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-I",
            str(ROOT),
            "-I",
            str(MODERN_C_INCLUDE),
            "-c",
            str(cpath),
            "-o",
            str(obj),
        ],
        timeout=60,
    )
    if cp.returncode != 0:
        raise AssertionError(f"cc failed for {cpath.name}:\n{cp.stderr}")
    cp = run(
        ["cc", str(obj)] + [str(o) for o in runtime_objs] + ["-o", str(out_bin)],
        timeout=60,
    )
    if cp.returncode != 0:
        raise AssertionError(f"link failed for {cpath.name}:\n{cp.stderr}")


def run_case(path, rel, workdir, runtime_objs, emitter):
    test = Test(path)
    if not test.parse():
        if test.failures:
            return (rel, test.failures)
        return (rel, None)

    case_dir = workdir / rel.replace("/", "_").replace(".lox", "")
    case_dir.mkdir(parents=True, exist_ok=True)
    lox_copy = case_dir / path.name
    lox_copy.write_bytes(path.read_bytes())

    emit = run([str(emitter), "--emit-c", str(lox_copy)], timeout=60)
    if test.expected_exit_code == 65:
        error_lines = emit.stderr.splitlines()
        test.validate_compile_errors(error_lines)
        if emit.returncode != 65:
            test.fail(
                f"Expected --emit-c return code 65 and got {emit.returncode}. "
                f"Stderr: {error_lines[:10]}"
            )
        if emit.stdout:
            test.fail("Expected no stdout from --emit-c.")
        cpath = lox_copy.with_suffix(".c")
        if cpath.exists():
            test.fail("Expected no generated .c file on compile error.")
        return (rel, test.failures or None)

    if emit.returncode != 0:
        test.fail(
            f"--emit-c failed with {emit.returncode}: {emit.stderr.splitlines()[:10]}"
        )
        return (rel, test.failures)

    cpath = lox_copy.with_suffix(".c")
    binary = case_dir / "a.out"
    try:
        compile_generated(cpath, binary, runtime_objs)
    except AssertionError as e:
        test.fail(str(e))
        return (rel, test.failures)

    try:
        result = run([str(binary)], timeout=20)
    except subprocess.TimeoutExpired:
        test.fail("Timed out")
        return (rel, test.failures)

    output_lines = result.stdout.splitlines()
    error_lines = result.stderr.splitlines()
    if test.expected_runtime_error is not None:
        test.validate_runtime_error(error_lines)
    else:
        test.validate_compile_errors(error_lines)
    if result.returncode != test.expected_exit_code:
        test.fail(
            f"Expected return code {test.expected_exit_code} and got "
            f"{result.returncode}. Stderr: {error_lines[:10]}"
        )
    test.validate_output(output_lines)
    return (rel, test.failures or None)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--test-dir",
        default="../craftinginterpreters/test",
        type=Path,
        help="path to the Crafting Interpreters test directory",
    )
    parser.add_argument(
        "--filter",
        action="append",
        default=[],
        help="only run tests whose relative path contains this substring",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=1,
        help="number of tests to compile/run in parallel",
    )
    parser.add_argument(
        "--emitter",
        default=str(ROOT / "main"),
        help="path to the Lox binary implementing --emit-c (default: ./main)",
    )
    args = parser.parse_args()

    test_dir = args.test_dir.resolve()
    if not test_dir.is_dir():
        parser.error(f"test directory not found: {args.test_dir}")

    tests = []
    for path in sorted(test_dir.rglob("*.lox")):
        rel = path.relative_to(test_dir.parent).as_posix()
        if "/benchmark/" in f"/{rel}":
            continue
        if rel.startswith(COMMON_SKIP_PREFIXES):
            continue
        if args.filter and not any(f in rel for f in args.filter):
            continue
        tests.append((path, rel))

    emitter = Path(args.emitter)
    if not emitter.is_absolute():
        emitter = ROOT / emitter
    if not emitter.exists():
        parser.error(f"emitter not found: {emitter}")

    with tempfile.TemporaryDirectory(prefix="cgen_suite_") as d:
        tmp = Path(d)
        runtime_objs = prepare_runtime(tmp)

        def work(item):
            path, rel = item
            return run_case(path, rel, tmp, runtime_objs, emitter)

        if args.jobs > 1:
            with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                results = list(pool.map(work, tests))
        else:
            results = [work(item) for item in tests]

    passed = failed = 0
    for rel, failures in results:
        if failures is None:
            passed += 1
            continue
        failed += 1
        print(f"FAIL {rel}")
        for failure in failures:
            print(f"     {failure}")
    print(f"\n{len(tests)} run: {passed} passed, {failed} failed")
    return 0 if failed == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
