// Shared state and helpers for the Lox VM. Long-lived storage lives in
// slot/slice pools owned by this module; indices keep values independent of
// the pools' backing arrays. Strings, closures, and upvalues are managed by
// the mark-sweep collector in gc.goose.

import std;
import slot_pool;
import slice_pool;

// --- values and objects --------------------------------------------------

enum Value {
    Nil,
    Bool { b: bool },
    Num { n: f64 },
    Str { id: i32 },
    Fun { id: i32 },
    Closure { id: i32 },
    Native { id: i32 },
}

const PAGE_SIZE = 256;
const INLINE_CODE_PAGES = 8;
const PAGE_DIR_BLOCK = 32;
const CONST_PAGE_SIZE = 64;
const INLINE_CONST_PAGES = 4;

struct PageDirBlock {
    ids: i32[PAGE_DIR_BLOCK] = [0; PAGE_DIR_BLOCK],
    next: i32 = -1,
}

// Small function metadata. Constants and code pages live in shared
// grow-only arenas and are reached through small page tables.
struct Func {
    name: i32 = -1,
    arity: i32 = 0,
    upvalue_count: i32 = 0,
    constant_count: i32 = 0,
    const_page_ids: i32[INLINE_CONST_PAGES] = [0; INLINE_CONST_PAGES],
    code_len: i32 = 0,
    page_count: i32 = 0,
    page_ids: i32[INLINE_CODE_PAGES] = [0; INLINE_CODE_PAGES],
    page_dir: i32 = -1,
    code_start: i32 = -1,
    const_start: i32 = -1,
}

// Closures keep only the run they own in the shared upvalue-id slice pool.
struct Closure {
    fun: i32 = 0,
    upvalue_start: i32 = 0,
    upvalue_count: i32 = 0,
    alive: bool = false,
    marked: bool = false,
}

struct Upvalue {
    location: i32 = 0,
    closed: Value = Value.Nil,
    next: i32 = -1,
    is_open: bool = false,
    alive: bool = false,
    marked: bool = false,
}

struct CallFrame {
    closure: i32 = 0,
    ip: i32 = 0,
    slots: i32 = 0,
}

// --- global storage ------------------------------------------------------

var source_store: u8[>..] = [];
var funs: Func[>..] = [];
var const_pages: Value[>..] = [];
var code_page_bytes: u8[>..] = [];
var code_page_lines: i32[>..] = [];
var code_page_count: i32 = 0;
var page_dirs: PageDirBlock[>..] = [];
var code_bytes: u8[>..] = [];
var code_lines: i32[>..] = [];
var const_values: Value[>..] = [];
var closures = slot_pool<Closure> {};
var closure_upvalues = slice_pool<i32> {};
var upvalues = slot_pool<Upvalue> {};

var vm_stack: Value[16384] = [Value.Nil; 16384];
var call_frames: CallFrame[64] = [CallFrame { .. }; 64];
var vm_stack_top: i32 = 0;
var vm_frame_count: i32 = 0;
var vm_open_upvalues: i32 = -1;
var clock_name_id: i32 = -1;

fn value_falsey(v: Value) -> bool {
    match v {
        Nil => true,
        Bool b => !b.b,
        _ => false,
    }
}

fn values_equal(a: Value, b: Value) -> bool {
    match a {
        Nil => {
            match b {
                Nil => { return true; },
                _ => { return false; },
            }
        },
        Bool x => {
            match b {
                Bool y => { return x.b == y.b; },
                _ => { return false; },
            }
        },
        Num x => {
            match b {
                Num y => { return x.n == y.n; },
                _ => { return false; },
            }
        },
        Str x => {
            match b {
                Str y => { return x.id == y.id; },
                _ => { return false; },
            }
        },
        Fun x => {
            match b {
                Fun y => { return x.id == y.id; },
                _ => { return false; },
            }
        },
        Closure x => {
            match b {
                Closure y => { return x.id == y.id; },
                _ => { return false; },
            }
        },
        Native x => {
            match b {
                Native y => { return x.id == y.id; },
                _ => { return false; },
            }
        },
    }
    return false;
}

// --- chunk byte access ---------------------------------------------------

fn set_func_const(fid: i32, idx: i32, value: Value) {
    let pi = idx / CONST_PAGE_SIZE;
    if pi >= INLINE_CONST_PAGES { abort("lox: too many constants"); }
    let off = idx % CONST_PAGE_SIZE;
    if off == 0 {
        let pid = (const_pages.len / CONST_PAGE_SIZE) as i32;
        for i in CONST_PAGE_SIZE { const_pages.push(Value.Nil); }
        funs[fid].const_page_ids[pi] = pid;
    }
    let pid = funs[fid].const_page_ids[pi];
    const_pages[pid * CONST_PAGE_SIZE + off] = value;
}

fn new_code_page() -> i32 {
    let pid = code_page_count;
    code_page_count += 1;
    for i in PAGE_SIZE {
        code_page_bytes.push(0);
        code_page_lines.push(0);
    }
    return pid;
}

inline fn func_page_id(fid: i32, pi: i32) -> i32 {
    if pi < INLINE_CODE_PAGES {
        return funs[fid].page_ids[pi];
    }
    let block_idx = (pi - INLINE_CODE_PAGES) / PAGE_DIR_BLOCK;
    let offset = (pi - INLINE_CODE_PAGES) % PAGE_DIR_BLOCK;
    var bid = funs[fid].page_dir;
    var k = 0;
    while k < block_idx {
        bid = page_dirs[bid].next;
        k += 1;
    }
    return page_dirs[bid].ids[offset];
}

fn set_func_page(fid: i32, pi: i32, pid: i32) {
    if pi < INLINE_CODE_PAGES {
        funs[fid].page_ids[pi] = pid;
        return;
    }
    let block_idx = (pi - INLINE_CODE_PAGES) / PAGE_DIR_BLOCK;
    let offset = (pi - INLINE_CODE_PAGES) % PAGE_DIR_BLOCK;
    if offset == 0 {
        let bid = page_dirs.len as i32;
        page_dirs.push(PageDirBlock { .. });
        if funs[fid].page_dir < 0 {
            funs[fid].page_dir = bid;
        } else {
            var prev = funs[fid].page_dir;
            var k = 0;
            while k + 1 < block_idx {
                prev = page_dirs[prev].next;
                k += 1;
            }
            page_dirs[prev].next = bid;
        }
        page_dirs[bid].ids[0] = pid;
    } else {
        var bid = funs[fid].page_dir;
        var k = 0;
        while k < block_idx {
            bid = page_dirs[bid].next;
            k += 1;
        }
        page_dirs[bid].ids[offset] = pid;
    }
}

fn write_chunk_byte(fid: i32, b: u8, line: i32) {
    let pos = funs[fid].code_len;
    let pi = pos / PAGE_SIZE;
    if pi >= funs[fid].page_count {
        let pid = new_code_page();
        set_func_page(fid, pi, pid);
        funs[fid].page_count = pi + 1;
    }
    let pid = func_page_id(fid, pi);
    let off = pos % PAGE_SIZE;
    code_page_bytes[pid * PAGE_SIZE + off] = b;
    code_page_lines[pid * PAGE_SIZE + off] = line;
    funs[fid].code_len = pos + 1;
}

inline fn func_code_slice(fid: i32) -> const u8[:] {
    let f .= funs[fid];
    return code_bytes[f.code_start..f.code_start + f.code_len];
}

fn code_set(fid: i32, pos: i32, b: u8) {
    let pi = pos / PAGE_SIZE;
    let pid = func_page_id(fid, pi);
    code_page_bytes[pid * PAGE_SIZE + (pos % PAGE_SIZE)] = b;
}

fn clear_compile_chunks() {
    code_page_bytes.clear();
    code_page_lines.clear();
    page_dirs.clear();
    code_page_count = 0;
    const_pages.clear();
}

fn flatten_functions(first_fid: i32) {
    var fid = first_fid;
    while fid < funs.len as i32 {
        let flen = funs[fid].code_len;
        let cstart = code_bytes.len as i32;
        funs[fid].code_start = cstart;
        var pi: i32 = 0;
        var p: i32 = 0;
        while p + PAGE_SIZE <= flen {
            let pid = func_page_id(fid, pi);
            var off: i32 = 0;
            while off < PAGE_SIZE {
                code_bytes.push(code_page_bytes[pid * PAGE_SIZE + off]);
                code_lines.push(code_page_lines[pid * PAGE_SIZE + off]);
                off += 1;
            }
            pi += 1;
            p += PAGE_SIZE;
        }
        if p < flen {
            let pid = func_page_id(fid, pi);
            var off: i32 = 0;
            while p + off < flen {
                code_bytes.push(code_page_bytes[pid * PAGE_SIZE + off]);
                code_lines.push(code_page_lines[pid * PAGE_SIZE + off]);
                off += 1;
            }
        }
        let count = funs[fid].constant_count;
        let vstart = const_values.len as i32;
        funs[fid].const_start = vstart;
        var k: i32 = 0;
        while k < count {
            let pi = k / CONST_PAGE_SIZE;
            let pid = funs[fid].const_page_ids[pi];
            const_values.push(const_pages[pid * CONST_PAGE_SIZE + (k % CONST_PAGE_SIZE)]);
            k += 1;
        }
        fid += 1;
    }
}

fn code_line(fid: i32, pos: i32) -> i32 {
    var p = pos;
    if p < 0 { p = 0; }
    return code_lines[funs[fid].code_start + p];
}
