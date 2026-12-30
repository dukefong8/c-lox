#!/usr/bin/env python3
"""Run the Crafting Interpreters Lox test suite against one or more binaries."""

import argparse
import re
import subprocess
import sys
from pathlib import Path

expected_output_re = re.compile(r"// expect: ?(.*)")
expected_error_re = re.compile(r"// (Error.*)")
error_line_re = re.compile(r"// \[((java|c) )?line (\d+)\] (Error.*)")
expected_runtime_error_re = re.compile(r"// expect runtime error: (.+)")
syntax_error_re = re.compile(r"\[.*line (\d+)\] (Error.+)")
stack_trace_re = re.compile(r"\[line (\d+)\]")
non_test_re = re.compile(r"// nontest")

# Standard clox suite skips shared by every interpreter.
COMMON_SKIP_PREFIXES = (
    "test/scanning/",
    "test/expressions/",
)


class Test:
    def __init__(self, path):
        self.path = path
        self.expected_output = []
        self.expected_errors = set()
        self.expected_runtime_error = None
        self.runtime_error_line = 0
        self.expected_exit_code = 0
        self.failures = []

    def parse(self):
        lines = self.path.read_text().splitlines()
        for line_num, line in enumerate(lines, 1):
            if non_test_re.search(line):
                return False

            m = expected_output_re.search(line)
            if m:
                self.expected_output.append((line_num, m.group(1)))
                continue

            m = expected_error_re.search(line)
            if m:
                self.expected_errors.add(f"[{line_num}] {m.group(1)}")
                self.expected_exit_code = 65
                continue

            m = error_line_re.search(line)
            if m:
                language = m.group(2)
                if language is None or language == "c":
                    self.expected_errors.add(f"[{m.group(3)}] {m.group(4)}")
                    self.expected_exit_code = 65
                continue

            m = expected_runtime_error_re.search(line)
            if m:
                self.runtime_error_line = line_num
                self.expected_runtime_error = m.group(1)
                self.expected_exit_code = 70
                continue

        if self.expected_errors and self.expected_runtime_error is not None:
            self.failures.append("TEST ERROR: Cannot expect both compile and runtime errors.")
            return False
        return True

    def fail(self, message, lines=None):
        self.failures.append(message)
        if lines:
            self.failures.extend(lines)

    def validate_runtime_error(self, error_lines):
        if len(error_lines) < 2:
            self.fail(f"Expected runtime error '{self.expected_runtime_error}' and got none.")
            return
        if error_lines[0] != self.expected_runtime_error:
            self.fail(f"Expected runtime error '{self.expected_runtime_error}' and got:")
            self.fail(error_lines[0])
        match = None
        for line in error_lines[1:]:
            match = stack_trace_re.search(line)
            if match:
                break
        if match is None:
            self.fail("Expected stack trace and got:", error_lines[1:])
        else:
            stack_line = int(match.group(1))
            if stack_line != self.runtime_error_line:
                self.fail(
                    f"Expected runtime error on line {self.runtime_error_line} "
                    f"but was on line {stack_line}."
                )

    def validate_compile_errors(self, error_lines):
        found_errors = set()
        unexpected_count = 0
        for line in error_lines:
            m = syntax_error_re.search(line)
            if m:
                err = f"[{m.group(1)}] {m.group(2)}"
                if err in self.expected_errors:
                    found_errors.add(err)
                else:
                    if unexpected_count < 10:
                        self.fail("Unexpected error:")
                        self.fail(line)
                    unexpected_count += 1
            elif line != "":
                if unexpected_count < 10:
                    self.fail("Unexpected output on stderr:")
                    self.fail(line)
                unexpected_count += 1
        if unexpected_count > 10:
            self.fail(f"(truncated {unexpected_count - 10} more...)")
        for err in sorted(self.expected_errors - found_errors):
            self.fail(f"Missing expected error: {err}")

    def validate_output(self, output_lines):
        if output_lines and output_lines[-1] == "":
            output_lines = output_lines[:-1]
        for index, line in enumerate(output_lines):
            if index >= len(self.expected_output):
                self.fail(f"Got output '{line}' when none was expected.")
                continue
            expected_line, expected = self.expected_output[index]
            if expected != line:
                self.fail(
                    f"Expected output '{expected}' on line {expected_line} and got '{line}'."
                )
        for index in range(len(output_lines), len(self.expected_output)):
            expected_line, expected = self.expected_output[index]
            self.fail(f"Missing expected output '{expected}' on line {expected_line}.")

    def run(self, executable):
        try:
            result = subprocess.run(
                [str(executable), str(self.path)],
                capture_output=True,
                text=True,
                timeout=20,
            )
        except subprocess.TimeoutExpired:
            self.fail("Timed out")
            return

        output_lines = result.stdout.splitlines()
        error_lines = result.stderr.splitlines()

        if self.expected_runtime_error is not None:
            self.validate_runtime_error(error_lines)
        else:
            self.validate_compile_errors(error_lines)

        if result.returncode != self.expected_exit_code:
            self.fail(
                f"Expected return code {self.expected_exit_code} and got "
                f"{result.returncode}. Stderr:",
                error_lines[:10],
            )
        self.validate_output(output_lines)


def run_suite(executable, test_dir):
    paths = sorted(test_dir.rglob("*.lox"))
    passed = failed = skipped = 0
    failed_tests = []

    for path in paths:
        rel = path.relative_to(test_dir.parent).as_posix()
        # Match the clox suite: skip early chapters and benchmarks.
        if "/benchmark/" in f"/{rel}":
            continue
        if rel.startswith(COMMON_SKIP_PREFIXES):
            skipped += 1
            continue

        test = Test(path)
        if not test.parse():
            if test.failures:
                failed += 1
                failed_tests.append((rel, test.failures))
            else:
                skipped += 1
            continue
        test.run(executable)
        if test.failures:
            failed += 1
            failed_tests.append((rel, test.failures))
        else:
            passed += 1

    for rel, failures in failed_tests:
        print(f"FAIL {rel}")
        for failure in failures:
            print(f"     {failure}")

    print(f"\n{executable}: {passed} passed, {failed} failed, {skipped} skipped")
    return failed == 0


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--test-dir",
        default="../craftinginterpreters/test",
        type=Path,
        help="path to the Crafting Interpreters test directory",
    )
    parser.add_argument("interpreters", nargs="+", type=Path)
    args = parser.parse_args()

    test_dir = args.test_dir.resolve()
    if not test_dir.is_dir():
        parser.error(f"test directory not found: {args.test_dir}")

    ok = True
    for executable in args.interpreters:
        if not executable.is_file():
            print(f"error: interpreter not found: {executable}", file=sys.stderr)
            ok = False
            continue
        if not run_suite(executable.resolve(), test_dir):
            ok = False
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
