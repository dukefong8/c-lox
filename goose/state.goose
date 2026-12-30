// Shared state and helpers for the Lox VM. Long-lived storage lives in
// slot/slice pools owned by this module; indices keep values independent of
// the pools' backing arrays. Strings, closures, upvalues, classes, instances,
// bound methods, and property/method tables are managed by the mark-sweep
// collector in gc.goose.

import std;
import slot_pool;
import slice_pool;
import .syntax;

// --- values and objects --------------------------------------------------

enum Value {
    Nil,
    Bool { b: bool },
    Num { n: f64 },
    Str { id: i32 },
    Fun { id: i32 },
    Closure { id: i32 },
    Native { id: i32 },
    Class { id: i32 },
    Instance { id: i32 },
    BoundMethod { id: i32 },
}

// Decoded fixed-size instruction stream. The compiler emits flat bytecode
// (opcode followed by operands); flatten_functions decodes it once into Op
// values so run_vm can dispatch with an enum match instead of a long chain of
// comparisons.
enum Op {
    Constant { idx: u8 },
    Nil,
    True,
    False,
    Pop,
    GetLocal { slot: u8 },
    SetLocal { slot: u8 },
    GetGlobal { idx: u8 },
    DefineGlobal { idx: u8 },
    SetGlobal { idx: u8 },
    GetUpvalue { slot: u8 },
    SetUpvalue { slot: u8 },
    Equal,
    Greater,
    Less,
    Add,
    Subtract,
    Multiply,
    Divide,
    Not,
    Negate,
    Print,
    Jump { offset: u16 },
    JumpIfFalse { offset: u16 },
    Loop { offset: u16 },
    Call { arg_count: u8 },
    Closure { idx: u8 },
    CloseUpvalue,
    Return,
    GetProperty { idx: u8 },
    SetProperty { idx: u8 },
    GetSuper { idx: u8 },
    Class { idx: u8 },
    Inherit,
    Method { idx: u8 },
    Invoke { idx: u8, arg_count: u8 },
    SuperInvoke { idx: u8, arg_count: u8 },
}

struct UpvalueDesc {
    is_local: bool = false,
    index: u8 = 0,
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
    upvalue_desc_start: i32 = -1,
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

struct ClassObj {
    name: i32 = -1,
    methods: i32 = -1,
    alive: bool = false,
    marked: bool = false,
}

struct InstanceObj {
    klass: i32 = -1,
    fields: i32 = -1,
    alive: bool = false,
    marked: bool = false,
}

struct BoundMethod {
    receiver: Value = Value.Nil,
    method: i32 = -1,
    alive: bool = false,
    marked: bool = false,
}

struct TableEntry {
    key: i32 = -1,
    value: Value = Value.Nil,
    next: i32 = -1,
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
var code_ops: Op[>..] = [];
var code_instr_lines: i32[>..] = [];
var upvalue_descs: UpvalueDesc[>..] = [];
var decode_map: i32[>..] = [];
var const_values: Value[>..] = [];
var closures = slot_pool<Closure> {};
var closure_upvalues = slice_pool<i32> {};
var upvalues = slot_pool<Upvalue> {};
var classes = slot_pool<ClassObj> {};
var instances = slot_pool<InstanceObj> {};
var bound_methods = slot_pool<BoundMethod> {};
var table_entries = slot_pool<TableEntry> {};

var vm_stack: Value[16384] = [Value.Nil; 16384];
var call_frames: CallFrame[64] = [CallFrame { .. }; 64];
var vm_stack_top: i32 = 0;
var vm_frame_count: i32 = 0;
var vm_open_upvalues: i32 = -1;
var clock_name_id: i32 = -1;
var init_name_id: i32 = -1;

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
        Class x => {
            match b {
                Class y => { return x.id == y.id; },
                _ => { return false; },
            }
        },
        Instance x => {
            match b {
                Instance y => { return x.id == y.id; },
                _ => { return false; },
            }
        },
        BoundMethod x => {
            match b {
                BoundMethod y => { return x.id == y.id; },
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

inline fn func_code_slice(fid: i32) -> const Op[:] {
    let f .= funs[fid];
    return code_ops[f.code_start..f.code_start + f.code_len];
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

fn value_fun_id(v: Value) -> i32 {
    match v {
        Fun f => { return f.id; },
        _ => { return -1; },
    }
}

fn op_operand_len(fid: i32, raw_start: i32, pos: i32, op: u8) -> i32 {
    if op == OP_JUMP || op == OP_JUMP_IF_FALSE || op == OP_LOOP ||
       op == OP_INVOKE || op == OP_SUPER_INVOKE {
        return 2;
    }
    if op == OP_CONSTANT || op == OP_GET_LOCAL || op == OP_SET_LOCAL ||
       op == OP_GET_GLOBAL || op == OP_DEFINE_GLOBAL || op == OP_SET_GLOBAL ||
       op == OP_GET_UPVALUE || op == OP_SET_UPVALUE || op == OP_CALL ||
       op == OP_GET_PROPERTY || op == OP_SET_PROPERTY || op == OP_GET_SUPER ||
       op == OP_CLASS || op == OP_METHOD {
        return 1;
    }
    if op == OP_CLOSURE {
        let idx = code_bytes[raw_start + pos + 1] as i32;
        let child = value_fun_id(const_values[funs[fid].const_start + idx]);
        return 1 + 2 * funs[child].upvalue_count;
    }
    return 0;
}

fn decode_function(fid: i32, raw_start: i32, raw_len: i32) {
    decode_map.clear();
    var n: i32 = 0;
    while n <= raw_len {
        decode_map.push(-1);
        n += 1;
    }
    var p: i32 = 0;
    var k: i32 = 0;
    while p < raw_len {
        decode_map[p] = k;
        let op = code_bytes[raw_start + p];
        p += 1 + op_operand_len(fid, raw_start, p, op);
        k += 1;
    }
    decode_map[raw_len] = k;

    let ops_start = code_ops.len as i32;
    let cstart = funs[fid].const_start;
    p = 0;
    k = 0;
    while p < raw_len {
        let op = code_bytes[raw_start + p];
        code_instr_lines.push(code_lines[raw_start + p]);
        if op == OP_CONSTANT {
            code_ops.push(Op.Constant { idx: code_bytes[raw_start + p + 1] });
        } else if op == OP_NIL {
            code_ops.push(Op.Nil);
        } else if op == OP_TRUE {
            code_ops.push(Op.True);
        } else if op == OP_FALSE {
            code_ops.push(Op.False);
        } else if op == OP_POP {
            code_ops.push(Op.Pop);
        } else if op == OP_GET_LOCAL {
            code_ops.push(Op.GetLocal { slot: code_bytes[raw_start + p + 1] });
        } else if op == OP_SET_LOCAL {
            code_ops.push(Op.SetLocal { slot: code_bytes[raw_start + p + 1] });
        } else if op == OP_GET_GLOBAL {
            code_ops.push(Op.GetGlobal { idx: code_bytes[raw_start + p + 1] });
        } else if op == OP_DEFINE_GLOBAL {
            code_ops.push(Op.DefineGlobal { idx: code_bytes[raw_start + p + 1] });
        } else if op == OP_SET_GLOBAL {
            code_ops.push(Op.SetGlobal { idx: code_bytes[raw_start + p + 1] });
        } else if op == OP_GET_UPVALUE {
            code_ops.push(Op.GetUpvalue { slot: code_bytes[raw_start + p + 1] });
        } else if op == OP_SET_UPVALUE {
            code_ops.push(Op.SetUpvalue { slot: code_bytes[raw_start + p + 1] });
        } else if op == OP_EQUAL {
            code_ops.push(Op.Equal);
        } else if op == OP_GREATER {
            code_ops.push(Op.Greater);
        } else if op == OP_LESS {
            code_ops.push(Op.Less);
        } else if op == OP_ADD {
            code_ops.push(Op.Add);
        } else if op == OP_SUBTRACT {
            code_ops.push(Op.Subtract);
        } else if op == OP_MULTIPLY {
            code_ops.push(Op.Multiply);
        } else if op == OP_DIVIDE {
            code_ops.push(Op.Divide);
        } else if op == OP_NOT {
            code_ops.push(Op.Not);
        } else if op == OP_NEGATE {
            code_ops.push(Op.Negate);
        } else if op == OP_PRINT {
            code_ops.push(Op.Print);
        } else if op == OP_JUMP {
            let off = ((code_bytes[raw_start + p + 1] as i32) << 8) |
                      code_bytes[raw_start + p + 2];
            let target = decode_map[p + 3 + off];
            code_ops.push(Op.Jump { offset: (target - k - 1) as u16 });
        } else if op == OP_JUMP_IF_FALSE {
            let off = ((code_bytes[raw_start + p + 1] as i32) << 8) |
                      code_bytes[raw_start + p + 2];
            let target = decode_map[p + 3 + off];
            code_ops.push(Op.JumpIfFalse { offset: (target - k - 1) as u16 });
        } else if op == OP_LOOP {
            let off = ((code_bytes[raw_start + p + 1] as i32) << 8) |
                      code_bytes[raw_start + p + 2];
            let target = decode_map[p + 3 - off];
            code_ops.push(Op.Loop { offset: (k + 1 - target) as u16 });
        } else if op == OP_CALL {
            code_ops.push(Op.Call { arg_count: code_bytes[raw_start + p + 1] });
        } else if op == OP_CLOSURE {
            let idx = code_bytes[raw_start + p + 1];
            let child = value_fun_id(const_values[cstart + idx]);
            let upc = funs[child].upvalue_count;
            funs[child].upvalue_desc_start = upvalue_descs.len as i32;
            var i: i32 = 0;
            while i < upc {
                let is_local = code_bytes[raw_start + p + 2 + 2 * i] != 0;
                let index = code_bytes[raw_start + p + 3 + 2 * i];
                upvalue_descs.push(UpvalueDesc { is_local: is_local, index: index });
                i += 1;
            }
            code_ops.push(Op.Closure { idx: idx });
        } else if op == OP_CLOSE_UPVALUE {
            code_ops.push(Op.CloseUpvalue);
        } else if op == OP_RETURN {
            code_ops.push(Op.Return);
        } else if op == OP_GET_PROPERTY {
            code_ops.push(Op.GetProperty { idx: code_bytes[raw_start + p + 1] });
        } else if op == OP_SET_PROPERTY {
            code_ops.push(Op.SetProperty { idx: code_bytes[raw_start + p + 1] });
        } else if op == OP_GET_SUPER {
            code_ops.push(Op.GetSuper { idx: code_bytes[raw_start + p + 1] });
        } else if op == OP_CLASS {
            code_ops.push(Op.Class { idx: code_bytes[raw_start + p + 1] });
        } else if op == OP_INHERIT {
            code_ops.push(Op.Inherit);
        } else if op == OP_METHOD {
            code_ops.push(Op.Method { idx: code_bytes[raw_start + p + 1] });
        } else if op == OP_INVOKE {
            code_ops.push(Op.Invoke {
                idx: code_bytes[raw_start + p + 1],
                arg_count: code_bytes[raw_start + p + 2],
            });
        } else if op == OP_SUPER_INVOKE {
            code_ops.push(Op.SuperInvoke {
                idx: code_bytes[raw_start + p + 1],
                arg_count: code_bytes[raw_start + p + 2],
            });
        }
        p += 1 + op_operand_len(fid, raw_start, p, op);
        k += 1;
    }
    funs[fid].code_start = ops_start;
    funs[fid].code_len = k;
}

fn flatten_functions(first_fid: i32) {
    code_bytes.clear();
    code_lines.clear();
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
    fid = first_fid;
    while fid < funs.len as i32 {
        let raw_start = funs[fid].code_start;
        let raw_len = funs[fid].code_len;
        decode_function(fid, raw_start, raw_len);
        fid += 1;
    }
    code_bytes.clear();
    code_lines.clear();
    decode_map.clear();
}

fn code_line(fid: i32, pos: i32) -> i32 {
    var p = pos;
    if p < 0 { p = 0; }
    return code_instr_lines[funs[fid].code_start + p];
}
