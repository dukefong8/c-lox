// Command-line entry point for the Goose Lox implementation.

import std;
import os;
import .state;
import .compiler;
import .vm;
import .cgen;

fn repl_loop() {
    loop {
        write_stdout("> ");
        flush_stdout();
        var line: u8[>..] = [];
        if !read_line(line) {
            write_stdout("\n");
            break;
        }
        interpret(line);
    }
}

fn run_file(path: const u8[:]) {
    var source: u8[>..] = [];
    if !read_file(path, source) {
        if is_dir(path) {
            source.clear();
        } else {
            write_stderr(str("Could not open file \"", path, "\".\n"));
            exit(74);
        }
    }
    let result = interpret(source);
    vm_release_file();
    if result == 65 { exit(65); }
    if result == 70 { exit(70); }
}

fn main() {
    vm_init();
    let argc = arg_count();
    if argc == 1 {
        repl_loop();
    } else if argc >= 3 {
        var first: u8[>..] = [];
        arg(1, first);
        if first == "--emit-c" {
            emit_c_files(argc);
        } else {
            write_stderr("Usage: clox [path] [--emit-c path...]\n");
            exit(64);
        }
    } else if argc == 2 {
        var path: u8[>..] = [];
        arg(1, path);
        run_file(path);
    } else {
        write_stderr("Usage: clox [path] [--emit-c path...]\n");
        exit(64);
    }
}

fn cgen_output_path(path: const u8[:]) -> u8[>..] {
    var stem = path.len;
    if path.len >= 4 && path[path.len - 4] == '.' && path[path.len - 3] == 'l' &&
       path[path.len - 2] == 'o' && path[path.len - 1] == 'x' {
        stem = path.len - 4;
    }
    var out: u8[>..] = [];
    out.append(path[0..stem]);
    out.append(".c");
    return out;
}

fn cgen_temp_path(out_path: const u8[:]) -> u8[>..] {
    var tmp: u8[>..] = [];
    tmp.append(out_path);
    tmp.append(".tmp");
    return tmp;
}

fn emit_c_one(path: const u8[:]) -> i32 {
    cg_release_file();
    defer cg_release_file();
    var source: u8[>..] = [];
    if !read_file(path, source) {
        if is_dir(path) {
            source.clear();
        } else {
            write_stderr(str("Could not open file \"", path, "\".\n"));
            exit(74);
        }
    }
    let base = source_store.len;
    source_store.append(source);
    let root = cg_parse_program(base, source.len);
    if p_had_error { return 65; }
    cg_check_program(root);
    if cgen_had_error { return 65; }
    let resolved = cg_resolve_program(root);
    if cgen_had_error { return 65; }
    let flat = cg_lower_program(resolved);
    if cgen_had_error { return 65; }
    let out_path = cgen_output_path(path);
    let tmp_path = cgen_temp_path(out_path);
    cg_sink_begin(tmp_path);
    if !cg_emit_program(flat) {
        cg_sink_reset();
        delete_file(tmp_path);
        return 65;
    }
    cg_sink_finish();
    let write_failed = cgen_sink_failed;
    cg_sink_reset();
    if write_failed {
        delete_file(tmp_path);
        write_stderr(str("Could not write file \"", out_path, "\".\n"));
        exit(74);
    }
    if !rename_file(tmp_path, out_path) {
        delete_file(tmp_path);
        write_stderr(str("Could not write file \"", out_path, "\".\n"));
        exit(74);
    }
    return 0;
}

fn emit_c_files(argc: i64) {
    // Precheck every input before compiling any, matching c-lox:
    // a bad path leaves no partial output behind.
    var i: i64 = 2;
    while i < argc {
        var path: u8[>..] = [];
        arg(i, path);
        var probe: u8[>..] = [];
        if !read_file(path, probe) && !is_dir(path) {
            write_stderr(str("Could not open file \"", path, "\".\n"));
            exit(74);
        }
        i += 1;
    }
    var exit_code: i32 = 0;
    i = 2;
    while i < argc {
        var path: u8[>..] = [];
        arg(i, path);
        if emit_c_one(path) != 0 {
            exit_code = 65;
        }
        i += 1;
    }
    if exit_code != 0 { exit(exit_code); }
}
