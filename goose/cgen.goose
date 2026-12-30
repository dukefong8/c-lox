// AST-to-C backend: parse, semantic checks, resolve, lower, and streaming C
// emission against the shared loxrt runtime.

import std;
import os;
import .state;
import .syntax;
import .scanner;

// Shared structures and arenas for the AST-to-C backend. Parsed AST and
// lowered IR have separate enum types stored in grow-only arenas; child
// links are arena indices so the enums stay non-recursive. Counts reset per
// input file so storage is reused across --emit-c files.

const NO_ID: i32 = -1;

enum Lit {
    Nil,
    Bool { value: bool },
    Num { tok: Tok },
    Str { tok: Tok },
}

// Parsed AST expressions. Child ids refer to the PExpr arena, except `args`
// which is a list id of PExpr ids.
enum PExpr {
    Literal { lit: Lit },
    Assign { name: Tok, value: i32 },
    Binary { op: Tok, left: i32, right: i32 },
    Call { paren: Tok, callee: i32, args: i32 },
    Get { name: Tok, object: i32 },
    Grouping { expr: i32 },
    Logical { op: Tok, left: i32, right: i32 },
    Set { name: Tok, object: i32, value: i32, line: i32 },
    Super { keyword: Tok, method: Tok },
    This { keyword: Tok },
    Unary { op: Tok, operand: i32 },
    Variable { name: Tok },
}

// Parsed AST statements. Child ids refer to PStmt/PExpr arenas or list ids.
enum PStmt {
    Block { stmts: i32 },
    Class { name: Tok, superclass: i32, methods: i32 },
    Expression { expr: i32 },
    Function { name: Tok, params: i32, body: i32 },
    If { cond: i32, then_branch: i32, else_branch: i32 },
    Print { expr: i32 },
    Return { keyword: Tok, value: i32 },
    Var { name: Tok, init: i32 },
    While { cond: i32, body: i32, end: Tok, header_end: Tok, had_condition: bool, had_increment: bool },
}

// Resolved/lowered IR expressions. No OOP variants survive check-core.
enum RExpr {
    Literal { lit: Lit },
    Var { name: Tok, uid: i32 },
    Assign { name: Tok, uid: i32, value: i32 },
    Binary { op: Tok, left: i32, right: i32 },
    Grouping { expr: i32 },
    Logical { op: Tok, left: i32, right: i32 },
    Unary { op: Tok, operand: i32 },
    Call { paren: Tok, callee: i32, args: i32 },
    Get { name: Tok, object: i32 },
    Set { name: Tok, object: i32, value: i32, line: i32 },
    Invoke { name: Tok, paren: Tok, object: i32, args: i32 },
    Super { keyword: Tok, method: Tok, this_uid: i32, super_uid: i32 },
    SuperInvoke { keyword: Tok, method: Tok, paren: Tok, this_uid: i32, super_uid: i32, args: i32 },
}

// Resolved/lowered IR statements.
enum RStmt {
    Block { stmts: i32 },
    Class { name: Tok, uid: i32, super_expr: i32, super_token: Tok, super_uid: i32, methods: i32 },
    Expression { expr: i32 },
    FunDecl { name: Tok, params: i32, body: i32, uid: i32, fid: i32 },
    If { cond: i32, then_branch: i32, else_branch: i32 },
    Print { expr: i32 },
    Return { value: i32 },
    VarDecl { name: Tok, init: i32, uid: i32 },
    While { cond: i32, body: i32, pre: i32 },
}

struct ListDesc { head: i32 = -1, tail: i32 = -1 }
struct ListCell { val: i32 = 0, next: i32 = -1 }
struct ParamDesc { tok: Tok = Tok { .. }, uid: i32 = -1 }

struct RMethod {
    name:           Tok  = Tok { .. },
    func_id:        i32  = 0,
    this_uid:       i32  = 0,
    is_initializer: bool = false,
    params:         i32  = -1,
    body:           i32  = -1,
}

struct ClassCtx {
    has_superclass: bool = false,
    this_uid:       i32  = 0,
    super_uid:      i32  = 0,
    enclosing:      i32  = -1,
}

struct FunDesc {
    name:           Tok  = Tok { .. },
    func_id:        i32  = 0,
    this_uid:       i32  = 0,
    is_initializer: bool = false,
    params:         i32  = -1,
    body:           i32  = -1,
}

var cg_p_exprs:        PExpr[>..]     = [];
var cg_p_expr_count:   i64            = 0;
var cg_p_stmts:        PStmt[>..]     = [];
var cg_p_stmt_count:   i64            = 0;
var cg_r_exprs:        RExpr[>..]     = [];
var cg_r_expr_count:   i64            = 0;
var cg_r_stmts:        RStmt[>..]     = [];
var cg_r_stmt_count:   i64            = 0;
var cg_p_params:       Tok[>..]       = [];
var cg_p_param_count:  i64            = 0;
var cg_lists:          ListDesc[>..]  = [];
var cg_list_count:     i64            = 0;
var cg_cells:          ListCell[>..]  = [];
var cg_cell_count:     i64            = 0;
var cg_params:         ParamDesc[>..] = [];
var cg_param_count:    i64            = 0;
var cg_r_methods:      RMethod[>..]   = [];
var cg_r_method_count: i64            = 0;
var cg_fun_descs:      FunDesc[>..]   = [];
var cg_fun_desc_count: i64            = 0;

// Synthetic token text lives in source_store so every Tok resolves through
// the same source offsets.
var syn_tmp_start:   i64 = -1;
var syn_bang_start:  i64 = -1;
var syn_clock_start: i64 = -1;
var syn_this_start:  i64 = -1;
var syn_super_start: i64 = -1;

fn init_cgen_synth() {
    if syn_tmp_start >= 0 { return; }
    syn_tmp_start = source_store.len;
    source_store.append("$t");
    syn_bang_start = source_store.len;
    source_store.append("!");
    syn_clock_start = source_store.len;
    source_store.append("clock");
    syn_this_start = source_store.len;
    source_store.append("this");
    syn_super_start = source_store.len;
    source_store.append("super");
}

fn cg_reset_arenas() {
    cg_p_expr_count = 0;
    cg_p_stmt_count = 0;
    cg_r_expr_count = 0;
    cg_r_stmt_count = 0;
    cg_p_param_count = 0;
    cg_list_count = 0;
    cg_cell_count = 0;
    cg_param_count = 0;
    cg_r_method_count = 0;
    cg_fun_desc_count = 0;
}

fn cg_alloc_pexpr(e: PExpr) -> i32 {
    let id = cg_p_expr_count as i32;
    if cg_p_expr_count < cg_p_exprs.len {
        cg_p_exprs[cg_p_expr_count] = e;
    } else {
        cg_p_exprs.push(e);
    }
    cg_p_expr_count += 1;
    return id;
}

fn cg_alloc_pstmt(s: PStmt) -> i32 {
    let id = cg_p_stmt_count as i32;
    if cg_p_stmt_count < cg_p_stmts.len {
        cg_p_stmts[cg_p_stmt_count] = s;
    } else {
        cg_p_stmts.push(s);
    }
    cg_p_stmt_count += 1;
    return id;
}

fn cg_alloc_rexpr(e: RExpr) -> i32 {
    let id = cg_r_expr_count as i32;
    if cg_r_expr_count < cg_r_exprs.len {
        cg_r_exprs[cg_r_expr_count] = e;
    } else {
        cg_r_exprs.push(e);
    }
    cg_r_expr_count += 1;
    return id;
}

fn cg_alloc_rstmt(s: RStmt) -> i32 {
    let id = cg_r_stmt_count as i32;
    if cg_r_stmt_count < cg_r_stmts.len {
        cg_r_stmts[cg_r_stmt_count] = s;
    } else {
        cg_r_stmts.push(s);
    }
    cg_r_stmt_count += 1;
    return id;
}

fn cg_alloc_pparam(tok: Tok) -> i32 {
    let id = cg_p_param_count as i32;
    if cg_p_param_count < cg_p_params.len {
        cg_p_params[cg_p_param_count] = tok;
    } else {
        cg_p_params.push(tok);
    }
    cg_p_param_count += 1;
    return id;
}

fn cg_new_list() -> i32 {
    let id = cg_list_count as i32;
    let d = ListDesc { head: -1, tail: -1 };
    if cg_list_count < cg_lists.len {
        cg_lists[cg_list_count] = d;
    } else {
        cg_lists.push(d);
    }
    cg_list_count += 1;
    return id;
}

fn cg_list_push(lid: i32, v: i32) {
    let cid = cg_cell_count as i32;
    let cell = ListCell { val: v, next: -1 };
    if cg_cell_count < cg_cells.len {
        cg_cells[cg_cell_count] = cell;
    } else {
        cg_cells.push(cell);
    }
    cg_cell_count += 1;
    if cg_lists[lid].head < 0 {
        cg_lists[lid].head = cid;
        cg_lists[lid].tail = cid;
    } else {
        let tail = cg_lists[lid].tail;
        cg_cells[tail].next = cid;
        cg_lists[lid].tail = cid;
    }
}

// Append all elements of src list onto out list.
fn cg_list_append_all(out_lid: i32, src_lid: i32) {
    var c = cg_lists[src_lid].head;
    while c >= 0 {
        cg_list_push(out_lid, cg_cells[c].val);
        c = cg_cells[c].next;
    }
}

fn cg_list_len(lid: i32) -> i32 {
    var n: i32 = 0;
    var c = cg_lists[lid].head;
    while c >= 0 {
        n += 1;
        c = cg_cells[c].next;
    }
    return n;
}

fn cg_alloc_param(tok: Tok, uid: i32) -> i32 {
    let id = cg_param_count as i32;
    let p = ParamDesc { tok: tok, uid: uid };
    if cg_param_count < cg_params.len {
        cg_params[cg_param_count] = p;
    } else {
        cg_params.push(p);
    }
    cg_param_count += 1;
    return id;
}

fn cg_alloc_rmethod(m: RMethod) -> i32 {
    let id = cg_r_method_count as i32;
    if cg_r_method_count < cg_r_methods.len {
        cg_r_methods[cg_r_method_count] = m;
    } else {
        cg_r_methods.push(m);
    }
    cg_r_method_count += 1;
    return id;
}

fn cg_alloc_class_ctx(c: ClassCtx) -> i32 {
    let id = cg_class_ctx_count as i32;
    if cg_class_ctx_count < cg_class_ctxs.len {
        cg_class_ctxs[cg_class_ctx_count] = c;
    } else {
        cg_class_ctxs.push(c);
    }
    cg_class_ctx_count += 1;
    return id;
}

fn cg_alloc_fun_desc(f: FunDesc) -> i32 {
    let id = cg_fun_desc_count as i32;
    if cg_fun_desc_count < cg_fun_descs.len {
        cg_fun_descs[cg_fun_desc_count] = f;
    } else {
        cg_fun_descs.push(f);
    }
    cg_fun_desc_count += 1;
    return id;
}

// --- tokens --------------------------------------------------------------

fn cg_tok_text(t: Tok) -> const u8[:] {
    return source_store[t.start..t.start + t.len];
}

fn cg_tok_eq_text(a: Tok, b: Tok) -> bool {
    if a.len != b.len { return false; }
    var i: i64 = 0;
    while i < a.len {
        if source_store[a.start + i] != source_store[b.start + i] { return false; }
        i += 1;
    }
    return true;
}

fn cg_tok_same(a: Tok, b: Tok) -> bool {
    return a.start == b.start && a.len == b.len;
}

fn cg_is_tmp(t: Tok) -> bool {
    if t.len != 2 { return false; }
    return source_store[t.start] == '$' && source_store[t.start + 1] == 't';
}

fn cg_tmp_token(line: i32) -> Tok {
    return Tok { kind: TK_IDENTIFIER, start: syn_tmp_start, len: 2, line: line };
}

fn cg_bang_token(line: i32) -> Tok {
    return Tok { kind: TK_BANG, start: syn_bang_start, len: 1, line: line };
}

// --- uid tables ----------------------------------------------------------

struct UidInfo { func: i32 = 0, flags: u8 = 0 }
const UID_GLOBAL: u8 = 1;
const UID_BOXED:  u8 = 2;

var uid_info_tbl: UidInfo[>..] = [];
var uid_toks:     Tok[>..]     = [];
var uid_count:    i32          = 0;

fn cg_reset_uids() { uid_count = 0; }

fn cg_new_uid(func_id: i32, tok: Tok, is_global: bool) -> i32 {
    uid_count += 1;
    let idx = uid_count - 1;
    let flags: u8 = if is_global { UID_GLOBAL } else { 0 };
    let info = UidInfo { func: func_id, flags: flags };
    if idx < uid_info_tbl.len {
        uid_info_tbl[idx] = info;
        uid_toks[idx] = tok;
    } else {
        uid_info_tbl.push(info);
        uid_toks.push(tok);
    }
    return uid_count;
}

fn cg_uid_func(uid: i32) -> i32 {
    if uid <= 0 || uid > uid_count { return -1; }
    return uid_info_tbl[uid - 1].func;
}

fn cg_uid_is_global(uid: i32) -> bool {
    if uid <= 0 || uid > uid_count { return false; }
    return (uid_info_tbl[uid - 1].flags & UID_GLOBAL) != 0;
}

fn cg_uid_is_boxed(uid: i32) -> bool {
    if uid <= 0 || uid > uid_count { return false; }
    return (uid_info_tbl[uid - 1].flags & UID_BOXED) != 0;
}

fn cg_uid_set_boxed(uid: i32) {
    uid_info_tbl[uid - 1].flags = uid_info_tbl[uid - 1].flags | UID_BOXED;
}

fn cg_uid_tok(uid: i32) -> Tok {
    return uid_toks[uid - 1];
}

// --- bindings and scopes -------------------------------------------------

struct Binding {
    start: i64 = 0,
    len:   i64 = 0,
    uid:   i32 = -1,
    next:  i32 = -1,
}

struct Scope {
    head:          i32  = -1,
    tail:          i32  = -1,
    parent:        i32  = -1,
    fid:           i32  = 0,
    script_direct: bool = false,
    local_slots:   i32  = 0,
}

var cg_bindings:      Binding[>..] = [];
var cg_binding_count: i64          = 0;
var cg_scopes:        Scope[>..]   = [];
var cg_scope_count:   i64          = 0;

fn cg_reset_scopes() {
    cg_binding_count = 0;
    cg_scope_count = 0;
}

fn cg_new_scope(parent: i32, fid: i32) -> i32 {
    let id = cg_scope_count as i32;
    let s = Scope { head: -1, tail: -1, parent: parent, fid: fid, script_direct: false, local_slots: 0 };
    if cg_scope_count < cg_scopes.len {
        cg_scopes[cg_scope_count] = s;
    } else {
        cg_scopes.push(s);
    }
    cg_scope_count += 1;
    return id;
}

fn cg_scope_add(sid: i32, start: i64, len: i64, uid: i32) {
    let bid = cg_binding_count as i32;
    let b = Binding { start: start, len: len, uid: uid, next: -1 };
    if cg_binding_count < cg_bindings.len {
        cg_bindings[cg_binding_count] = b;
    } else {
        cg_bindings.push(b);
    }
    cg_binding_count += 1;
    if cg_scopes[sid].head < 0 {
        cg_scopes[sid].head = bid;
        cg_scopes[sid].tail = bid;
    } else {
        let tail = cg_scopes[sid].tail;
        cg_bindings[tail].next = bid;
        cg_scopes[sid].tail = bid;
    }
}

// --- uses and function parents -------------------------------------------

struct Use { uid: i32 = 0, user: i32 = 0 }
var cg_uses:              Use[>..] = [];
var cg_use_count:         i64      = 0;
var cg_func_parent:       i32[>..] = [];
var cg_func_parent_count: i64      = 0;

// Bytecode-compatibility limits and class/module state.
var cg_const_counts:       i32[>..]      = [];
var cg_local_counts:       i32[>..]      = [];
var cg_upval_lids:         i32[>..]      = [];
var cg_class_ctxs:         ClassCtx[>..] = [];
var cg_class_ctx_count:    i64           = 0;
var cgen_current_class:    i32           = -1;
var cgen_emit_initializer: bool          = false;
var cgen_clock_declared:   bool          = false;

fn cg_reset_uses() {
    cg_use_count = 0;
    cg_func_parent_count = 0;
}

fn cg_push_use(uid: i32, user_func: i32) {
    let use = Use { uid: uid, user: user_func };
    if cg_use_count < cg_uses.len {
        cg_uses[cg_use_count] = use;
    } else {
        cg_uses.push(use);
    }
    cg_use_count += 1;
}

fn cg_push_func_parent(parent: i32) {
    if cg_func_parent_count < cg_func_parent.len {
        cg_func_parent[cg_func_parent_count] = parent;
    } else {
        cg_func_parent.push(parent);
    }
    cg_func_parent_count += 1;
}

// --- shared cgen state ---------------------------------------------------

var cgen_had_error:  bool    = false;
var cgen_func_count: i32     = 0;
var cgen_clock_uid:  i32     = 0;
var cgen_out:        u8[>..] = [];
var cgen_emit_func:  i32     = 0;
const CGEN_SINK_LIMIT: i64 = 49152;
var cgen_sink_path:   u8[>..] = [];
var cgen_sink_active: bool    = false;
var cgen_sink_failed: bool    = false;

fn cg_reset_all() {
    cgen_had_error = false;
    cgen_func_count = 0;
    cgen_clock_uid = 0;
    cgen_emit_func = 0;
    cgen_emit_initializer = false;
    cgen_current_class = -1;
    cgen_clock_declared = false;
    cgen_out.clear();
    cgen_sink_path.clear();
    cgen_sink_active = false;
    cgen_sink_failed = false;
    source_store.clear();
    syn_tmp_start = -1;
    syn_bang_start = -1;
    syn_clock_start = -1;
    syn_this_start = -1;
    syn_super_start = -1;
    cg_p_exprs.clear();
    cg_p_stmts.clear();
    cg_r_exprs.clear();
    cg_r_stmts.clear();
    cg_p_params.clear();
    cg_lists.clear();
    cg_cells.clear();
    cg_params.clear();
    cg_r_methods.clear();
    cg_fun_descs.clear();
    cg_const_counts.clear();
    cg_local_counts.clear();
    cg_upval_lids.clear();
    cg_class_ctxs.clear();
    cg_class_ctx_count = 0;
    cg_reset_arenas();
    uid_info_tbl.clear();
    uid_toks.clear();
    cg_reset_uids();
    cg_bindings.clear();
    cg_scopes.clear();
    cg_reset_scopes();
    cg_uses.clear();
    cg_func_parent.clear();
    cg_reset_uses();
}

// --- errors and output ---------------------------------------------------

fn cgen_error(line: i32, message: const u8[:]) {
    var b: u8[>..] = [];
    format(b, "[line ", line, "] Error: ", message, "\n");
    write_stderr(b);
    cgen_had_error = true;
}

fn cgen_error_at(tok: Tok, message: const u8[:]) {
    report_token_error(tok, message);
    cgen_had_error = true;
}

fn cg_sink_flush() {
    if !cgen_sink_active || cgen_sink_failed { cgen_out.clear(); return; }
    if cgen_out.len == 0 { return; }
    if !append_file(cgen_sink_path, cgen_out) {
        cgen_sink_failed = true;
    }
    cgen_out.clear();
}

fn cg_maybe_flush() {
    if cgen_sink_active && cgen_out.len >= CGEN_SINK_LIMIT {
        cg_sink_flush();
    }
}

fn cg_sink_begin(path: const u8[:]) {
    cgen_out.clear();
    cgen_sink_path.clear();
    cgen_sink_path.append(path);
    cgen_sink_failed = false;
    cgen_sink_active = true;
    if !write_file(cgen_sink_path, "") {
        cgen_sink_failed = true;
    }
}

fn cg_sink_finish() {
    cg_sink_flush();
}

fn cg_sink_reset() {
    cgen_out.clear();
    cgen_sink_path.clear();
    cgen_sink_active = false;
    cgen_sink_failed = false;
}

fn out_str(s: const u8[:]) {
    if cgen_sink_failed { return; }
    cgen_out.append(s);
    cg_maybe_flush();
}

fn out_int(v: i32) {
    if cgen_sink_failed { return; }
    format_int(cgen_out, v);
    cg_maybe_flush();
}

fn out_i64(v: i64) {
    if cgen_sink_failed { return; }
    format_int(cgen_out, v);
    cg_maybe_flush();
}

fn out_indent(depth: i32) {
    if cgen_sink_failed { return; }
    var i: i32 = 0;
    while i < depth * 2 {
        cgen_out.push(' ');
        i += 1;
    }
    cg_maybe_flush();
}

// Full Lox parser producing AST nodes for the AST-to-C backend. Mirrors
// parser.c's recovery: fatal errors unwind to the innermost declaration via
// a flag, non-fatal errors keep parsing and resync at declaration boundaries.

const PARSE_MAX_DECL_DEPTH: i32 = 64;

var p_prev:       Token = Token { .. };
var p_cur:        Token = Token { .. };
var p_had_error:  bool  = false;
var p_panic:      bool  = false;
var p_thrown:     bool  = false;
var p_decl_depth: i32   = 0;

fn ptok(t: Token) -> Tok {
    return t;
}

fn p_error_at_token(token: Token, message: const u8[:]) {
    if p_panic { return; }
    p_panic = true;
    report_token_error(token, message);
    p_had_error = true;
}

fn p_error(token: Token, message: const u8[:]) {
    p_error_at_token(token, message);
}

fn p_error_at_current(message: const u8[:]) {
    p_error_at_token(p_cur, message);
}

fn p_throw_at(token: Token, message: const u8[:]) {
    p_error_at_token(token, message);
    p_thrown = true;
}

fn p_throw_at_current(message: const u8[:]) {
    p_throw_at(p_cur, message);
}

fn p_is_at_end() -> bool {
    return p_cur.kind == TK_EOF;
}

fn p_check(kind: i32) -> bool {
    if p_is_at_end() { return false; }
    return p_cur.kind == kind;
}

fn p_advance() {
    p_prev = p_cur;
    loop {
        p_cur = scan_token();
        if p_cur.kind != TK_ERROR { break; }
        p_error_at_current(scan_error_message(p_cur.err));
    }
}

fn p_match(kind: i32) -> bool {
    if p_check(kind) {
        p_advance();
        return true;
    }
    return false;
}

fn p_consume(kind: i32, message: const u8[:]) -> Token {
    if p_check(kind) {
        p_advance();
        return p_prev;
    }
    p_throw_at_current(message);
    return Token { .. };
}

fn p_consume_soft(kind: i32, message: const u8[:]) {
    if p_check(kind) {
        p_advance();
    } else {
        p_error_at_current(message);
    }
}

fn p_is_stmt_start(kind: i32) -> bool {
    return kind == TK_CLASS || kind == TK_FUN || kind == TK_VAR || kind == TK_FOR ||
        kind == TK_IF || kind == TK_WHILE || kind == TK_PRINT || kind == TK_RETURN;
}

fn p_synchronize() {
    p_advance();
    while !p_is_at_end() {
        if p_prev.kind == TK_SEMICOLON { break; }
        if p_is_stmt_start(p_cur.kind) {
            p_panic = false;
            return;
        }
        p_advance();
    }
    p_panic = false;
}

fn p_resync() {
    p_panic = false;
    while !p_is_at_end() {
        if p_prev.kind == TK_SEMICOLON { return; }
        if p_is_stmt_start(p_cur.kind) { return; }
        p_advance();
    }
}

// --- declarations --------------------------------------------------------

recursive fn p_declaration() -> i32 {
    if p_decl_depth >= PARSE_MAX_DECL_DEPTH {
        p_error_at_current("Declaration nesting too deep.");
        p_synchronize();
        return -1;
    }
    p_decl_depth += 1;
    var result: i32 = -1;
    if p_match(TK_CLASS) {
        result = p_class_declaration();
    } else if p_match(TK_FUN) {
        result = p_function(false);
    } else if p_match(TK_VAR) {
        result = p_var_declaration();
    } else {
        result = p_statement();
    }
    if p_thrown {
        p_thrown = false;
        p_synchronize();
        result = -1;
    } else if p_panic {
        p_resync();
    }
    p_decl_depth -= 1;
    return result;
}

recursive fn p_class_declaration() -> i32 {
    let name = p_consume(TK_IDENTIFIER, "Expect class name.");
    if p_thrown { return -1; }
    var superclass: i32 = -1;
    if p_match(TK_LESS) {
        let super_name = p_consume(TK_IDENTIFIER, "Expect superclass name.");
        if p_thrown { return -1; }
        if super_name.len == name.len && token_text(super_name) == token_text(name) {
            p_error(super_name, "A class can't inherit from itself.");
        }
        superclass = cg_alloc_pexpr(PExpr.Variable { name: ptok(super_name) });
    }
    p_consume(TK_LEFT_BRACE, "Expect '{' before class body.");
    if p_thrown { return -1; }
    let methods = cg_new_list();
    while !p_check(TK_RIGHT_BRACE) && !p_is_at_end() {
        let m = p_function(true);
        if p_thrown { return -1; }
        if m >= 0 { cg_list_push(methods, m); }
    }
    p_consume(TK_RIGHT_BRACE, "Expect '}' after class body.");
    if p_thrown { return -1; }
    return cg_alloc_pstmt(PStmt.Class { name: ptok(name), superclass: superclass, methods: methods });
}

recursive fn p_function(is_method: bool) -> i32 {
    var name: Token = Token { .. };
    if is_method {
        name = p_consume(TK_IDENTIFIER, "Expect method name.");
    } else {
        name = p_consume(TK_IDENTIFIER, "Expect function name.");
    }
    if p_thrown { return -1; }
    if is_method {
        p_consume(TK_LEFT_PAREN, "Expect '(' after method name.");
    } else {
        p_consume(TK_LEFT_PAREN, "Expect '(' after function name.");
    }
    if p_thrown { return -1; }
    let params = cg_new_list();
    var param_count: i32 = 0;
    if !p_check(TK_RIGHT_PAREN) {
        loop {
            if param_count >= 255 {
                p_error(p_cur, "Can't have more than 255 parameters.");
            }
            let param = p_consume(TK_IDENTIFIER, "Expect parameter name.");
            if p_thrown { return -1; }
            let pid = cg_alloc_pparam(ptok(param));
            cg_list_push(params, pid);
            param_count += 1;
            if !p_match(TK_COMMA) { break; }
        }
    }
    p_consume_soft(TK_RIGHT_PAREN, "Expect ')' after parameters.");
    if is_method {
        p_consume_soft(TK_LEFT_BRACE, "Expect '{' before method body.");
    } else {
        p_consume_soft(TK_LEFT_BRACE, "Expect '{' before function body.");
    }
    let body = cg_new_list();
    p_block(body);
    if p_thrown { return -1; }
    return cg_alloc_pstmt(PStmt.Function { name: ptok(name), params: params, body: body });
}

recursive fn p_var_declaration() -> i32 {
    let name = p_consume(TK_IDENTIFIER, "Expect variable name.");
    if p_thrown { return -1; }
    var initializer: i32 = -1;
    if p_match(TK_EQUAL) {
        initializer = p_expression();
        if p_thrown { return -1; }
    }
    p_consume(TK_SEMICOLON, "Expect ';' after variable declaration.");
    if p_thrown { return -1; }
    return cg_alloc_pstmt(PStmt.Var { name: ptok(name), init: initializer });
}

recursive fn p_statement() -> i32 {
    if p_throw_check() { return -1; }
    if p_match(TK_FOR) { return p_for_statement(); }
    if p_match(TK_IF) { return p_if_statement(); }
    if p_match(TK_PRINT) { return p_print_statement(); }
    if p_match(TK_RETURN) { return p_return_statement(); }
    if p_match(TK_WHILE) { return p_while_statement(); }
    if p_match(TK_LEFT_BRACE) {
        let stmts = cg_new_list();
        p_block(stmts);
        if p_thrown { return -1; }
        return cg_alloc_pstmt(PStmt.Block { stmts: stmts });
    }
    return p_expression_statement();
}

fn p_throw_check() -> bool {
    return p_thrown;
}

recursive fn p_expression_statement() -> i32 {
    let expr = p_expression();
    if p_thrown { return -1; }
    p_consume(TK_SEMICOLON, "Expect ';' after expression.");
    if p_thrown { return -1; }
    return cg_alloc_pstmt(PStmt.Expression { expr: expr });
}

recursive fn p_print_statement() -> i32 {
    let value = p_expression();
    if p_thrown { return -1; }
    p_consume(TK_SEMICOLON, "Expect ';' after value.");
    if p_thrown { return -1; }
    return cg_alloc_pstmt(PStmt.Print { expr: value });
}

recursive fn p_return_statement() -> i32 {
    let keyword = p_prev;
    var value: i32 = -1;
    if !p_check(TK_SEMICOLON) {
        value = p_expression();
        if p_thrown { return -1; }
    }
    p_consume(TK_SEMICOLON, "Expect ';' after return value.");
    if p_thrown { return -1; }
    return cg_alloc_pstmt(PStmt.Return { keyword: ptok(keyword), value: value });
}

recursive fn p_if_statement() -> i32 {
    p_consume(TK_LEFT_PAREN, "Expect '(' after 'if'.");
    if p_thrown { return -1; }
    let condition = p_expression();
    if p_thrown { return -1; }
    p_consume(TK_RIGHT_PAREN, "Expect ')' after if condition.");
    if p_thrown { return -1; }
    let then_branch = p_statement();
    if p_thrown { return -1; }
    var else_branch: i32 = -1;
    if p_match(TK_ELSE) {
        else_branch = p_statement();
        if p_thrown { return -1; }
    }
    return cg_alloc_pstmt(PStmt.If { cond: condition, then_branch: then_branch, else_branch: else_branch });
}

recursive fn p_while_statement() -> i32 {
    p_consume(TK_LEFT_PAREN, "Expect '(' after 'while'.");
    if p_thrown { return -1; }
    let condition = p_expression();
    if p_thrown { return -1; }
    p_consume(TK_RIGHT_PAREN, "Expect ')' after condition.");
    if p_thrown { return -1; }
    let body = p_statement();
    if p_thrown { return -1; }
    let end = ptok(p_prev);
    return cg_alloc_pstmt(PStmt.While {
        cond: condition, body: body, end: end,
        header_end: end, had_condition: true, had_increment: false,
    });
}

recursive fn p_for_statement() -> i32 {
    p_consume(TK_LEFT_PAREN, "Expect '(' after 'for'.");
    if p_thrown { return -1; }

    var initializer: i32 = -1;
    if p_match(TK_SEMICOLON) {
        initializer = -1;
    } else if p_match(TK_VAR) {
        initializer = p_var_declaration();
        if p_thrown { return -1; }
    } else {
        initializer = p_expression_statement();
        if p_thrown { return -1; }
    }

    var condition: i32 = -1;
    if !p_check(TK_SEMICOLON) {
        condition = p_expression();
        if p_thrown { return -1; }
    }
    let had_condition = condition >= 0;
    p_consume(TK_SEMICOLON, "Expect ';' after loop condition.");
    if p_thrown { return -1; }

    var increment: i32 = -1;
    if !p_check(TK_RIGHT_PAREN) {
        increment = p_expression();
        if p_thrown { return -1; }
    }
    let had_increment = increment >= 0;
    let right_paren = p_consume(TK_RIGHT_PAREN, "Expect ')' after for clauses.");
    if p_thrown { return -1; }

    var body = p_statement();
    if p_thrown { return -1; }
    let end = ptok(p_prev);

    if increment >= 0 {
        let seq = cg_new_list();
        cg_list_push(seq, body);
        let inc_stmt = cg_alloc_pstmt(PStmt.Expression { expr: increment });
        cg_list_push(seq, inc_stmt);
        body = cg_alloc_pstmt(PStmt.Block { stmts: seq });
    }

    if condition < 0 {
        condition = cg_alloc_pexpr(PExpr.Literal { lit: Lit.Bool { value: true } });
    }
    body = cg_alloc_pstmt(PStmt.While {
        cond: condition, body: body, end: end,
        header_end: ptok(right_paren),
        had_condition: had_condition, had_increment: had_increment,
    });

    if initializer >= 0 {
        let seq = cg_new_list();
        cg_list_push(seq, initializer);
        cg_list_push(seq, body);
        body = cg_alloc_pstmt(PStmt.Block { stmts: seq });
    }
    return body;
}

recursive fn p_block(statements: i32) {
    while !p_check(TK_RIGHT_BRACE) && !p_is_at_end() {
        let decl = p_declaration();
        if p_thrown { return; }
        if decl >= 0 { cg_list_push(statements, decl); }
    }
    p_consume(TK_RIGHT_BRACE, "Expect '}' after block.");
}

// --- expressions ---------------------------------------------------------

recursive fn p_expression() -> i32 {
    return p_assignment();
}

recursive fn p_assignment() -> i32 {
    let expr = p_logic_or();
    if p_thrown { return -1; }
    if p_match(TK_EQUAL) {
        let equals = p_prev;
        let value = p_assignment();
        if p_thrown { return -1; }
        if expr >= 0 {
            match cg_p_exprs[expr] {
                Variable v => {
                    return cg_alloc_pexpr(PExpr.Assign { name: v.name, value: value });
                },
                Get g => {
                    return cg_alloc_pexpr(PExpr.Set {
                        name: g.name, object: g.object, value: value, line: p_prev.line,
                    });
                },
                _ => {
                    p_error(equals, "Invalid assignment target.");
                },
            }
        }
    }
    return expr;
}

recursive fn p_logic_or() -> i32 {
    var expr = p_logic_and();
    if p_thrown { return -1; }
    while p_match(TK_OR) {
        let op = p_prev;
        let right = p_logic_and();
        if p_thrown { return -1; }
        expr = cg_alloc_pexpr(PExpr.Logical { op: ptok(op), left: expr, right: right });
    }
    return expr;
}

recursive fn p_logic_and() -> i32 {
    var expr = p_equality();
    if p_thrown { return -1; }
    while p_match(TK_AND) {
        let op = p_prev;
        let right = p_equality();
        if p_thrown { return -1; }
        expr = cg_alloc_pexpr(PExpr.Logical { op: ptok(op), left: expr, right: right });
    }
    return expr;
}

recursive fn p_equality() -> i32 {
    var expr = p_comparison();
    if p_thrown { return -1; }
    while p_check(TK_BANG_EQUAL) || p_check(TK_EQUAL_EQUAL) {
        p_advance();
        let op = p_prev;
        let right = p_comparison();
        if p_thrown { return -1; }
        expr = cg_alloc_pexpr(PExpr.Binary { op: ptok(op), left: expr, right: right });
    }
    return expr;
}

recursive fn p_comparison() -> i32 {
    var expr = p_term();
    if p_thrown { return -1; }
    while p_check(TK_GREATER) || p_check(TK_GREATER_EQUAL) || p_check(TK_LESS) || p_check(TK_LESS_EQUAL) {
        p_advance();
        let op = p_prev;
        let right = p_term();
        if p_thrown { return -1; }
        expr = cg_alloc_pexpr(PExpr.Binary { op: ptok(op), left: expr, right: right });
    }
    return expr;
}

recursive fn p_term() -> i32 {
    var expr = p_factor();
    if p_thrown { return -1; }
    while p_check(TK_MINUS) || p_check(TK_PLUS) {
        p_advance();
        let op = p_prev;
        let right = p_factor();
        if p_thrown { return -1; }
        expr = cg_alloc_pexpr(PExpr.Binary { op: ptok(op), left: expr, right: right });
    }
    return expr;
}

recursive fn p_factor() -> i32 {
    var expr = p_unary();
    if p_thrown { return -1; }
    while p_check(TK_SLASH) || p_check(TK_STAR) {
        p_advance();
        let op = p_prev;
        let right = p_unary();
        if p_thrown { return -1; }
        expr = cg_alloc_pexpr(PExpr.Binary { op: ptok(op), left: expr, right: right });
    }
    return expr;
}

recursive fn p_unary() -> i32 {
    if p_check(TK_BANG) || p_check(TK_MINUS) {
        p_advance();
        let op = p_prev;
        let right = p_unary();
        if p_thrown { return -1; }
        return cg_alloc_pexpr(PExpr.Unary { op: ptok(op), operand: right });
    }
    return p_call();
}

recursive fn p_finish_call(callee: i32) -> i32 {
    let arguments = cg_new_list();
    var arg_count: i32 = 0;
    if !p_check(TK_RIGHT_PAREN) {
        loop {
            if arg_count >= 255 {
                p_error(p_cur, "Can't have more than 255 arguments.");
            }
            let a = p_expression();
            if p_thrown { return -1; }
            cg_list_push(arguments, a);
            arg_count += 1;
            if !p_match(TK_COMMA) { break; }
        }
    }
    let paren = p_consume(TK_RIGHT_PAREN, "Expect ')' after arguments.");
    if p_thrown { return -1; }
    return cg_alloc_pexpr(PExpr.Call { paren: ptok(paren), callee: callee, args: arguments });
}

recursive fn p_call() -> i32 {
    var expr = p_primary();
    if p_thrown { return -1; }
    loop {
        if p_match(TK_LEFT_PAREN) {
            expr = p_finish_call(expr);
            if p_thrown { return -1; }
        } else if p_match(TK_DOT) {
            let name = p_consume(TK_IDENTIFIER, "Expect property name after '.'.");
            if p_thrown { return -1; }
            expr = cg_alloc_pexpr(PExpr.Get { name: ptok(name), object: expr });
        } else {
            break;
        }
    }
    return expr;
}

recursive fn p_primary() -> i32 {
    if p_match(TK_FALSE) {
        return cg_alloc_pexpr(PExpr.Literal { lit: Lit.Bool { value: false } });
    }
    if p_match(TK_TRUE) {
        return cg_alloc_pexpr(PExpr.Literal { lit: Lit.Bool { value: true } });
    }
    if p_match(TK_NIL) {
        return cg_alloc_pexpr(PExpr.Literal { lit: Lit.Nil });
    }
    if p_match(TK_NUMBER) {
        return cg_alloc_pexpr(PExpr.Literal { lit: Lit.Num { tok: ptok(p_prev) } });
    }
    if p_match(TK_STRING) {
        return cg_alloc_pexpr(PExpr.Literal { lit: Lit.Str { tok: ptok(p_prev) } });
    }
    if p_match(TK_SUPER) {
        let keyword = p_prev;
        p_consume(TK_DOT, "Expect '.' after 'super'.");
        if p_thrown { return -1; }
        let method = p_consume(TK_IDENTIFIER, "Expect superclass method name.");
        if p_thrown { return -1; }
        return cg_alloc_pexpr(PExpr.Super { keyword: ptok(keyword), method: ptok(method) });
    }
    if p_match(TK_THIS) {
        return cg_alloc_pexpr(PExpr.This { keyword: ptok(p_prev) });
    }
    if p_match(TK_IDENTIFIER) {
        return cg_alloc_pexpr(PExpr.Variable { name: ptok(p_prev) });
    }
    if p_match(TK_LEFT_PAREN) {
        let expr = p_expression();
        if p_thrown { return -1; }
        p_consume(TK_RIGHT_PAREN, "Expect ')' after expression.");
        if p_thrown { return -1; }
        return cg_alloc_pexpr(PExpr.Grouping { expr: expr });
    }
    p_throw_at_current("Expect expression.");
    return -1;
}

fn cg_parse_program(base: i64, length: i64) -> i32 {
    init_cgen_synth();
    p_had_error = false;
    p_panic = false;
    p_thrown = false;
    p_decl_depth = 0;
    p_prev = Token { .. };
    p_cur = Token { .. };
    init_scanner(base, length);
    p_advance();
    let root = cg_new_list();
    while !p_is_at_end() {
        let decl = p_declaration();
        if decl >= 0 { cg_list_push(root, decl); }
    }
    return root;
}

// check-core and resolve-scopes passes of the AST-to-C backend.

// --- Pass 1: check-core --------------------------------------------------

struct CheckCtx {
    in_fun:    bool = false,
    in_class:  bool = false,
    has_super: bool = false,
    in_init:   bool = false,
}

recursive fn cg_check_expr(eid: i32, ctx: CheckCtx) {
    match cg_p_exprs[eid] {
        Literal _ => {},
        Assign a => { cg_check_expr(a.value, ctx); },
        Binary b => {
            cg_check_expr(b.left, ctx);
            cg_check_expr(b.right, ctx);
        },
        Call c => {
            cg_check_expr(c.callee, ctx);
            var cell = cg_lists[c.args].head;
            while cell >= 0 {
                cg_check_expr(cg_cells[cell].val, ctx);
                cell = cg_cells[cell].next;
            }
        },
        Get g => { cg_check_expr(g.object, ctx); },
        Grouping g => { cg_check_expr(g.expr, ctx); },
        Logical l => {
            cg_check_expr(l.left, ctx);
            cg_check_expr(l.right, ctx);
        },
        Set s => {
            cg_check_expr(s.object, ctx);
            cg_check_expr(s.value, ctx);
        },
        Super s => {
            if !ctx.in_class {
                cgen_error_at(s.keyword, "Can't use 'super' outside of a class.");
            } else if !ctx.has_super {
                cgen_error_at(s.keyword, "Can't use 'super' in a class with no superclass.");
            }
        },
        This t => {
            if !ctx.in_class {
                cgen_error_at(t.keyword, "Can't use 'this' outside of a class.");
            }
        },
        Unary u => { cg_check_expr(u.operand, ctx); },
        Variable _ => {},
    }
}

recursive fn cg_check_stmt(sid: i32, ctx: CheckCtx) {
    match cg_p_stmts[sid] {
        Block b => {
            var cell = cg_lists[b.stmts].head;
            while cell >= 0 {
                cg_check_stmt(cg_cells[cell].val, ctx);
                cell = cg_cells[cell].next;
            }
        },
        Class c => {
            if c.superclass >= 0 {
                cg_check_expr(c.superclass, ctx);
            }
            let has_super = c.superclass >= 0;
            var cell = cg_lists[c.methods].head;
            while cell >= 0 {
                let mid = cg_cells[cell].val;
                match cg_p_stmts[mid] {
                    Function mf => {
                        let is_init = mf.name.len == 4 && cg_tok_text(mf.name) == "init";
                        let mctx = CheckCtx {
                            in_fun:    true,
                            in_class:  true,
                            has_super: has_super,
                            in_init:   is_init,
                        };
                        var bcell = cg_lists[mf.body].head;
                        while bcell >= 0 {
                            cg_check_stmt(cg_cells[bcell].val, mctx);
                            bcell = cg_cells[bcell].next;
                        }
                    },
                    _ => {},
                }
                cell = cg_cells[cell].next;
            }
        },
        Expression e => { cg_check_expr(e.expr, ctx); },
        Function f => {
            let fctx = CheckCtx {
                in_fun:    true,
                in_class:  ctx.in_class,
                has_super: ctx.has_super,
                in_init:   false,
            };
            var cell = cg_lists[f.body].head;
            while cell >= 0 {
                cg_check_stmt(cg_cells[cell].val, fctx);
                cell = cg_cells[cell].next;
            }
        },
        If i => {
            cg_check_expr(i.cond, ctx);
            cg_check_stmt(i.then_branch, ctx);
            if i.else_branch >= 0 {
                cg_check_stmt(i.else_branch, ctx);
            }
        },
        Print p => { cg_check_expr(p.expr, ctx); },
        Return r => {
            if !ctx.in_fun {
                cgen_error_at(r.keyword, "Can't return from top-level code.");
            } else if ctx.in_init && r.value >= 0 {
                cgen_error_at(r.keyword, "Can't return a value from an initializer.");
            }
            if r.value >= 0 {
                cg_check_expr(r.value, ctx);
            }
        },
        Var v => {
            if v.init >= 0 {
                cg_check_expr(v.init, ctx);
            }
        },
        While w => {
            cg_check_expr(w.cond, ctx);
            cg_check_stmt(w.body, ctx);
        },
    }
}

// --- Pass 2: resolve-scopes ----------------------------------------------

fn cg_scope_bind(sid: i32, tok: Tok) -> i32 {
    if cg_scopes[sid].script_direct {
        var c = cg_scopes[sid].head;
        while c >= 0 {
            if cg_bindings[c].len == tok.len {
                var same = true;
                var i: i64 = 0;
                while i < tok.len {
                    if source_store[cg_bindings[c].start + i] != source_store[tok.start + i] {
                        same = false;
                        break;
                    }
                    i += 1;
                }
                if same {
                    return cg_bindings[c].uid;
                }
            }
            c = cg_bindings[c].next;
        }
        let uid = cg_new_uid(cg_scopes[sid].fid, tok, true);
        cg_scope_add(sid, tok.start, tok.len, uid);
        return uid;
    }
    var c = cg_scopes[sid].head;
    while c >= 0 {
        let b_len = cg_bindings[c].len;
        if b_len == tok.len {
            var same = true;
            var i: i64 = 0;
            while i < tok.len {
                if source_store[cg_bindings[c].start + i] != source_store[tok.start + i] {
                    same = false;
                    break;
                }
                i += 1;
            }
            if same {
                cgen_error_at(tok, "Already a variable with this name in this scope.");
                return -1;
            }
        }
        c = cg_bindings[c].next;
    }
    let fid = cg_scopes[sid].fid;
    if cg_local_counts[fid] >= 256 {
        cgen_error_at(tok, "Too many local variables in function.");
        return -1;
    }
    cg_local_counts[fid] += 1;
    cg_scopes[sid].local_slots += 1;
    let uid = cg_new_uid(fid, tok, false);
    cg_scope_add(sid, tok.start, tok.len, uid);
    return uid;
}

fn cg_scope_reuse_or_bind(sid: i32, tok: Tok) -> i32 {
    var c = cg_scopes[sid].head;
    while c >= 0 {
        if cg_bindings[c].start == tok.start && cg_bindings[c].len == tok.len {
            return cg_bindings[c].uid;
        }
        c = cg_bindings[c].next;
    }
    return cg_scope_bind(sid, tok);
}

// Lookup walks the scope chain, and within a scope the last matching binding
// wins (script redefinition shadows earlier globals).
fn cg_scope_lookup(sid: i32, tok: Tok) -> bool, i32, i32 {
    var s = sid;
    while s >= 0 {
        var found_uid:  i32 = -1;
        var found_func: i32 = -1;
        var c = cg_scopes[s].head;
        while c >= 0 {
            if cg_bindings[c].len == tok.len {
                var same = true;
                var i: i64 = 0;
                while i < tok.len {
                    if source_store[cg_bindings[c].start + i] != source_store[tok.start + i] {
                        same = false;
                        break;
                    }
                    i += 1;
                }
                if same {
                    found_uid = cg_bindings[c].uid;
                    found_func = cg_scopes[s].fid;
                }
            }
            c = cg_bindings[c].next;
        }
        if found_uid >= 0 {
            return true, found_uid, found_func;
        }
        s = cg_scopes[s].parent;
    }
    return false, -1, -1;
}

fn cg_begin_function(parent_func: i32) -> i32 {
    cgen_func_count += 1;
    let fid = cgen_func_count;
    cg_push_func_parent(parent_func);
    cg_const_counts.push(0);
    cg_local_counts.push(1);
    cg_upval_lids.push(-1);
    return fid;
}

fn cg_add_constant(fid: i32, tok: Tok) {
    if cgen_had_error { return; }
    if fid < 0 || fid >= cg_const_counts.len { return; }
    if cg_const_counts[fid] >= 256 {
        cgen_error_at(tok, "Too many constants in one chunk.");
        return;
    }
    cg_const_counts[fid] += 1;
}

fn cg_upvals_of(fid: i32) -> i32 {
    if cg_upval_lids[fid] < 0 {
        cg_upval_lids[fid] = cg_new_list();
    }
    return cg_upval_lids[fid];
}

fn cg_upvalue_count(fid: i32) -> i32 {
    if fid <= 0 || fid >= cg_upval_lids.len { return 0; }
    let lid = cg_upval_lids[fid];
    if lid < 0 { return 0; }
    return cg_list_len(lid);
}

recursive fn cg_add_upvalue_chain(fid: i32, decl_func: i32, uid: i32, tok: Tok) {
    if cgen_had_error || fid <= 0 || fid == decl_func { return; }
    let parent = cg_func_parent[fid - 1];
    cg_add_upvalue_chain(parent, decl_func, uid, tok);
    if cgen_had_error { return; }
    let uv = cg_upvals_of(fid);
    var c = cg_lists[uv].head;
    while c >= 0 {
        if cg_cells[c].val == uid { return; }
        c = cg_cells[c].next;
    }
    if cg_list_len(uv) >= 256 {
        cgen_error_at(tok, "Too many closure variables in function.");
        return;
    }
    cg_list_push(uv, uid);
}

fn cg_check_variable_reference(uid: i32, decl_func: i32, user_func: i32, tok: Tok) {
    if cgen_had_error { return; }
    if uid >= 0 && !cg_uid_is_global(uid) && decl_func != user_func {
        cg_add_upvalue_chain(user_func, decl_func, uid, tok);
    } else if uid < 0 || cg_uid_is_global(uid) {
        cg_add_constant(user_func, tok);
    }
}

fn cg_record_use(uid: i32, decl_func: i32, user_func: i32) {
    cg_push_use(uid, user_func);
    if uid > 0 && decl_func != user_func && !cg_uid_is_global(uid) {
        cg_uid_set_boxed(uid);
    }
}

recursive fn cg_resolve_args(sid: i32, args_lid: i32) -> i32 {
    let rargs = cg_new_list();
    var cell = cg_lists[args_lid].head;
    while cell >= 0 {
        let a = cg_resolve_expr(sid, cg_cells[cell].val);
        if cgen_had_error { return rargs; }
        cg_list_push(rargs, a);
        cell = cg_cells[cell].next;
    }
    return rargs;
}

fn cg_resolve_super_context(keyword: Tok) -> bool, i32, i32 {
    if cgen_current_class < 0 {
        cgen_error_at(keyword, "Can't use 'super' outside of a class.");
        return false, -1, -1;
    }
    let c = cg_class_ctxs[cgen_current_class];
    if !c.has_superclass {
        cgen_error_at(keyword, "Can't use 'super' in a class with no superclass.");
        return false, -1, -1;
    }
    return true, c.this_uid, c.super_uid;
}

fn cg_resolve_synthetic_use(sid: i32, uid: i32, tok: Tok) {
    let decl_func = cg_uid_func(uid);
    let user_func = cg_scopes[sid].fid;
    cg_check_variable_reference(uid, decl_func, user_func, tok);
    if cgen_had_error { return; }
    cg_record_use(uid, decl_func, user_func);
}

fn cg_syn_ident(start: i64, len: i64, line: i32) -> Tok {
    return Tok { kind: TK_IDENTIFIER, start: start, len: len, line: line };
}

recursive fn cg_resolve_expr(sid: i32, eid: i32) -> i32 {
    if cgen_had_error { return NO_ID; }
    let user_func = cg_scopes[sid].fid;
    match cg_p_exprs[eid] {
        Literal l => {
            match l.lit {
                Num n => { cg_add_constant(user_func, n.tok); },
                Str s => { cg_add_constant(user_func, s.tok); },
                _ => {},
            }
            if cgen_had_error { return NO_ID; }
            return cg_alloc_rexpr(RExpr.Literal { lit: l.lit });
        },
        Assign a => {
            let found, uid, decl_func = cg_scope_lookup(sid, a.name);
            cg_check_variable_reference(uid, decl_func, user_func, a.name);
            if cgen_had_error { return NO_ID; }
            let value = cg_resolve_expr(sid, a.value);
            if cgen_had_error { return NO_ID; }
            if uid >= 0 {
                cg_record_use(uid, decl_func, user_func);
            }
            let use_uid = if found { uid } else { NO_ID };
            return cg_alloc_rexpr(RExpr.Assign { name: a.name, uid: use_uid, value: value });
        },
        Binary b => {
            let l = cg_resolve_expr(sid, b.left);
            if cgen_had_error { return NO_ID; }
            let r = cg_resolve_expr(sid, b.right);
            if cgen_had_error { return NO_ID; }
            return cg_alloc_rexpr(RExpr.Binary { op: b.op, left: l, right: r });
        },
        Call c => {
            var handled = true;
            var result = NO_ID;
            match cg_p_exprs[c.callee] {
                Get g => {
                    let obj = cg_resolve_expr(sid, g.object);
                    if cgen_had_error { return NO_ID; }
                    cg_add_constant(user_func, g.name);
                    if cgen_had_error { return NO_ID; }
                    let rargs = cg_resolve_args(sid, c.args);
                    if cgen_had_error { return NO_ID; }
                    result = cg_alloc_rexpr(RExpr.Invoke {
                        name:   g.name,
                        paren:  c.paren,
                        object: obj,
                        args:   rargs,
                    });
                },
                Super s => {
                    let ok, this_uid, super_uid = cg_resolve_super_context(s.keyword);
                    if !ok { return NO_ID; }
                    cg_add_constant(user_func, s.method);
                    if cgen_had_error { return NO_ID; }
                    cg_resolve_synthetic_use(sid, this_uid, s.method);
                    if cgen_had_error { return NO_ID; }
                    let rargs = cg_resolve_args(sid, c.args);
                    if cgen_had_error { return NO_ID; }
                    cg_resolve_synthetic_use(sid, super_uid, s.method);
                    if cgen_had_error { return NO_ID; }
                    result = cg_alloc_rexpr(RExpr.SuperInvoke {
                        keyword:   s.keyword,
                        method:    s.method,
                        paren:     c.paren,
                        this_uid:  this_uid,
                        super_uid: super_uid,
                        args:      rargs,
                    });
                },
                _ => { handled = false; },
            }
            if handled { return result; }
            let callee = cg_resolve_expr(sid, c.callee);
            if cgen_had_error { return NO_ID; }
            let rargs = cg_resolve_args(sid, c.args);
            if cgen_had_error { return NO_ID; }
            return cg_alloc_rexpr(RExpr.Call { paren: c.paren, callee: callee, args: rargs });
        },
        Get g => {
            let obj = cg_resolve_expr(sid, g.object);
            if cgen_had_error { return NO_ID; }
            cg_add_constant(user_func, g.name);
            if cgen_had_error { return NO_ID; }
            return cg_alloc_rexpr(RExpr.Get { name: g.name, object: obj });
        },
        Grouping g => {
            let x = cg_resolve_expr(sid, g.expr);
            if cgen_had_error { return NO_ID; }
            return cg_alloc_rexpr(RExpr.Grouping { expr: x });
        },
        Logical l => {
            let left = cg_resolve_expr(sid, l.left);
            if cgen_had_error { return NO_ID; }
            let right = cg_resolve_expr(sid, l.right);
            if cgen_had_error { return NO_ID; }
            return cg_alloc_rexpr(RExpr.Logical { op: l.op, left: left, right: right });
        },
        Set s => {
            let obj = cg_resolve_expr(sid, s.object);
            if cgen_had_error { return NO_ID; }
            cg_add_constant(user_func, s.name);
            if cgen_had_error { return NO_ID; }
            let val = cg_resolve_expr(sid, s.value);
            if cgen_had_error { return NO_ID; }
            return cg_alloc_rexpr(RExpr.Set {
                name: s.name, object: obj, value: val, line: s.line,
            });
        },
        Super s => {
            let ok, this_uid, super_uid = cg_resolve_super_context(s.keyword);
            if !ok { return NO_ID; }
            cg_add_constant(user_func, s.method);
            if cgen_had_error { return NO_ID; }
            cg_resolve_synthetic_use(sid, this_uid, s.method);
            if cgen_had_error { return NO_ID; }
            cg_resolve_synthetic_use(sid, super_uid, s.method);
            if cgen_had_error { return NO_ID; }
            return cg_alloc_rexpr(RExpr.Super {
                keyword:   s.keyword,
                method:    s.method,
                this_uid:  this_uid,
                super_uid: super_uid,
            });
        },
        This t => {
            if cgen_current_class < 0 {
                cgen_error_at(t.keyword, "Can't use 'this' outside of a class.");
                return NO_ID;
            }
            let uid = cg_class_ctxs[cgen_current_class].this_uid;
            let decl_func = cg_uid_func(uid);
            cg_check_variable_reference(uid, decl_func, user_func, t.keyword);
            if cgen_had_error { return NO_ID; }
            cg_record_use(uid, decl_func, user_func);
            return cg_alloc_rexpr(RExpr.Var { name: t.keyword, uid: uid });
        },
        Unary u => {
            let x = cg_resolve_expr(sid, u.operand);
            if cgen_had_error { return NO_ID; }
            return cg_alloc_rexpr(RExpr.Unary { op: u.op, operand: x });
        },
        Variable v => {
            let found, uid, decl_func = cg_scope_lookup(sid, v.name);
            cg_check_variable_reference(uid, decl_func, user_func, v.name);
            if cgen_had_error { return NO_ID; }
            if uid >= 0 {
                cg_record_use(uid, decl_func, user_func);
            }
            let use_uid = if found { uid } else { NO_ID };
            return cg_alloc_rexpr(RExpr.Var { name: v.name, uid: use_uid });
        },
    }
    return NO_ID;
}

recursive fn cg_resolve_branch(sid: i32, stmt_id: i32) -> i32 {
    let child = cg_new_scope(sid, cg_scopes[sid].fid);
    return cg_resolve_stmt(child, stmt_id);
}

recursive fn cg_init_uses_uid(eid: i32, target: i32) -> bool {
    match cg_r_exprs[eid] {
        Literal _ => { return false; },
        Var v => { return v.uid == target; },
        Assign a => {
            if a.uid == target { return true; }
            return cg_init_uses_uid(a.value, target);
        },
        Binary b => {
            if cg_init_uses_uid(b.left, target) { return true; }
            return cg_init_uses_uid(b.right, target);
        },
        Grouping g => { return cg_init_uses_uid(g.expr, target); },
        Logical l => {
            if cg_init_uses_uid(l.left, target) { return true; }
            return cg_init_uses_uid(l.right, target);
        },
        Unary u => { return cg_init_uses_uid(u.operand, target); },
        Call c => {
            if cg_init_uses_uid(c.callee, target) { return true; }
            var cell = cg_lists[c.args].head;
            while cell >= 0 {
                if cg_init_uses_uid(cg_cells[cell].val, target) { return true; }
                cell = cg_cells[cell].next;
            }
            return false;
        },
        Get g => { return cg_init_uses_uid(g.object, target); },
        Set s => {
            if cg_init_uses_uid(s.object, target) { return true; }
            return cg_init_uses_uid(s.value, target);
        },
        Invoke inv => {
            if cg_init_uses_uid(inv.object, target) { return true; }
            var cell = cg_lists[inv.args].head;
            while cell >= 0 {
                if cg_init_uses_uid(cg_cells[cell].val, target) { return true; }
                cell = cg_cells[cell].next;
            }
            return false;
        },
        Super _ => { return false; },
        SuperInvoke inv => {
            var cell = cg_lists[inv.args].head;
            while cell >= 0 {
                if cg_init_uses_uid(cg_cells[cell].val, target) { return true; }
                cell = cg_cells[cell].next;
            }
            return false;
        },
    }
}

recursive fn cg_r_expr_bytecode_size(eid: i32) -> i64 {
    match cg_r_exprs[eid] {
        Literal l => {
            match l.lit {
                Num _ => { return 2; },
                Str _ => { return 2; },
                _ => { return 1; },
            }
        },
        Var _ => { return 2; },
        Assign a => { return 2 + cg_r_expr_bytecode_size(a.value); },
        Binary b => {
            var op_bytes: i64 = 1;
            if b.op.kind == TK_BANG_EQUAL || b.op.kind == TK_GREATER_EQUAL ||
               b.op.kind == TK_LESS_EQUAL {
                op_bytes = 2;
            }
            return cg_r_expr_bytecode_size(b.left) + op_bytes +
                cg_r_expr_bytecode_size(b.right);
        },
        Grouping g => { return cg_r_expr_bytecode_size(g.expr); },
        Logical l => {
            let op_bytes: i64 = if l.op.kind == TK_AND { 4 } else { 7 };
            return cg_r_expr_bytecode_size(l.left) + op_bytes +
                cg_r_expr_bytecode_size(l.right);
        },
        Unary u => { return 1 + cg_r_expr_bytecode_size(u.operand); },
        Call c => {
            return cg_r_expr_bytecode_size(c.callee) +
                cg_r_expr_list_bytecode_size(c.args) + 2;
        },
        Get g => { return cg_r_expr_bytecode_size(g.object) + 2; },
        Set s => {
            return cg_r_expr_bytecode_size(s.object) +
                cg_r_expr_bytecode_size(s.value) + 2;
        },
        Invoke inv => {
            return cg_r_expr_bytecode_size(inv.object) +
                cg_r_expr_list_bytecode_size(inv.args) + 3;
        },
        Super _ => { return 6; },
        SuperInvoke inv => {
            return cg_r_expr_list_bytecode_size(inv.args) + 7;
        },
    }
}

fn cg_r_expr_list_bytecode_size(lid: i32) -> i64 {
    var n: i64 = 0;
    var c = cg_lists[lid].head;
    while c >= 0 {
        n += cg_r_expr_bytecode_size(cg_cells[c].val);
        c = cg_cells[c].next;
    }
    return n;
}

recursive fn cg_r_stmt_bytecode_size(stmt_id: i32) -> i64 {
    match cg_r_stmts[stmt_id] {
        Block b => {
            var n: i64 = 0;
            var c = cg_lists[b.stmts].head;
            while c >= 0 {
                n += cg_r_stmt_bytecode_size(cg_cells[c].val);
                c = cg_cells[c].next;
            }
            c = cg_lists[b.stmts].head;
            while c >= 0 {
                let sid = cg_cells[c].val;
                match cg_r_stmts[sid] {
                    VarDecl v => {
                        if !cg_uid_is_global(v.uid) { n += 1; }
                    },
                    FunDecl f => {
                        if !cg_uid_is_global(f.uid) { n += 1; }
                    },
                    Class cl => {
                        if !cg_uid_is_global(cl.uid) { n += 1; }
                    },
                    _ => {},
                }
                c = cg_cells[c].next;
            }
            return n;
        },
        Class cl => {
            var n: i64 = 2;
            if cg_uid_is_global(cl.uid) { n += 2; }
            if cl.super_expr >= 0 {
                n += cg_r_expr_bytecode_size(cl.super_expr);
                n += 2;
                n += 1;
                n += 1;
            }
            n += 2;
            var c = cg_lists[cl.methods].head;
            while c >= 0 {
                let m = cg_r_methods[cg_cells[c].val];
                n += 4 + 2 * (cg_upvalue_count(m.func_id) as i64);
                c = cg_cells[c].next;
            }
            n += 1;
            return n;
        },
        Expression e => { return cg_r_expr_bytecode_size(e.expr) + 1; },
        FunDecl f => {
            var n: i64 = 2 + 2 * (cg_upvalue_count(f.fid) as i64);
            if cg_uid_is_global(f.uid) { n += 2; }
            return n;
        },
        If i => {
            var n: i64 = cg_r_expr_bytecode_size(i.cond) + 8 +
                cg_r_stmt_bytecode_size(i.then_branch);
            if i.else_branch >= 0 {
                n += cg_r_stmt_bytecode_size(i.else_branch);
            }
            return n;
        },
        Print p => { return cg_r_expr_bytecode_size(p.expr) + 1; },
        Return r => {
            if r.value < 0 { return 2; }
            return cg_r_expr_bytecode_size(r.value) + 1;
        },
        VarDecl v => {
            let n0: i64 = if v.init >= 0 { cg_r_expr_bytecode_size(v.init) } else { 1 };
            var n = n0;
            if cg_uid_is_global(v.uid) { n += 2; }
            return n;
        },
        While w => {
            return cg_r_expr_bytecode_size(w.cond) +
                cg_r_stmt_bytecode_size(w.body) + 8;
        },
    }
}

fn cg_check_loop_limits(cond: i32, body: i32, end_tok: Tok, header_tok: Tok,
                        had_condition: bool, had_increment: bool) -> bool {
    let cond_block: i64 = if had_condition { cg_r_expr_bytecode_size(cond) + 4 } else { 0 };
    let total: i64 = cg_r_stmt_bytecode_size(body);
    var body_bytes: i64 = total;
    var inc_bytes: i64 = 0;
    if had_increment {
        match cg_r_stmts[body] {
            Block b => {
                var c = cg_lists[b.stmts].head;
                var last = -1;
                while c >= 0 {
                    last = c;
                    c = cg_cells[c].next;
                }
                if last >= 0 {
                    match cg_r_stmts[cg_cells[last].val] {
                        Expression e => {
                            inc_bytes = cg_r_expr_bytecode_size(e.expr);
                            body_bytes = total - (inc_bytes + 1);
                        },
                        _ => {},
                    }
                }
            },
            _ => {},
        }
        if cond_block + inc_bytes + 7 > 65535 {
            cgen_error_at(header_tok, "Loop body too large.");
            return false;
        }
        if inc_bytes + 4 > 65535 {
            cgen_error_at(header_tok, "Too much code to jump over.");
            return false;
        }
        if inc_bytes + body_bytes + 7 > 65535 {
            cgen_error_at(end_tok, "Loop body too large.");
            return false;
        }
        if had_condition && inc_bytes + body_bytes + 11 > 65535 {
            cgen_error_at(end_tok, "Too much code to jump over.");
            return false;
        }
    } else if had_condition {
        if cond_block + body_bytes + 3 > 65535 {
            cgen_error_at(end_tok, "Loop body too large.");
            return false;
        }
        if body_bytes + 4 > 65535 {
            cgen_error_at(end_tok, "Too much code to jump over.");
            return false;
        }
    } else if body_bytes + 3 > 65535 {
        cgen_error_at(end_tok, "Loop body too large.");
        return false;
    }
    return true;
}

recursive fn cg_resolve_stmt(sid: i32, stmt_id: i32) -> i32 {
    if cgen_had_error { return NO_ID; }
    let scope_fid = cg_scopes[sid].fid;
    match cg_p_stmts[stmt_id] {
        Block b => {
            let bsid = cg_new_scope(sid, scope_fid);
            let body = cg_new_list();
            cg_resolve_list(bsid, b.stmts, body);
            if cgen_had_error { return NO_ID; }
            if cg_scopes[bsid].local_slots > 0 {
                cg_local_counts[cg_scopes[bsid].fid] -= cg_scopes[bsid].local_slots;
            }
            return cg_alloc_rstmt(RStmt.Block { stmts: body });
        },
        Class c => {
            cg_add_constant(scope_fid, c.name);
            if cgen_had_error { return NO_ID; }
            let uid = cg_scope_reuse_or_bind(sid, c.name);
            if cgen_had_error { return NO_ID; }
            if uid == cgen_clock_uid { cgen_clock_declared = true; }
            let is_global = cg_uid_is_global(uid);

            var super_expr = NO_ID;
            var super_tok = c.name;
            var super_uid: i32 = 0;
            let has_super = c.superclass >= 0;
            if has_super {
                match cg_p_exprs[c.superclass] {
                    Variable v => { super_tok = v.name; },
                    _ => { super_tok = c.name; },
                }
                super_expr = cg_resolve_expr(sid, c.superclass);
                if cgen_had_error { return NO_ID; }
                if cg_local_counts[scope_fid] >= 256 {
                    cgen_error_at(super_tok, "Too many local variables in function.");
                    return NO_ID;
                }
                cg_local_counts[scope_fid] += 1;
                if is_global {
                    cg_add_constant(scope_fid, c.name);
                    if cgen_had_error { return NO_ID; }
                }
                super_uid = cg_new_uid(scope_fid,
                    cg_syn_ident(syn_super_start, 5, super_tok.line), false);
            }

            if is_global {
                cg_add_constant(scope_fid, c.name);
                if cgen_had_error { return NO_ID; }
            }

            let methods_out = cg_new_list();
            var mcell = cg_lists[c.methods].head;
            while mcell >= 0 {
                let mid = cg_cells[mcell].val;
                match cg_p_stmts[mid] {
                    Function mf => {
                        cg_add_constant(scope_fid, mf.name);
                        if cgen_had_error { return NO_ID; }
                        let fid = cg_begin_function(scope_fid);
                        let this_tok = cg_syn_ident(syn_this_start, 4, mf.name.line);
                        let this_uid = cg_new_uid(fid, this_tok, false);
                        let cctx = cg_alloc_class_ctx(ClassCtx {
                            has_superclass: has_super,
                            this_uid:       this_uid,
                            super_uid:      super_uid,
                            enclosing:      cgen_current_class,
                        });
                        let saved_class = cgen_current_class;
                        cgen_current_class = cctx;
                        let fscope = cg_new_scope(sid, fid);
                        let rparams = cg_new_list();
                        var pcell = cg_lists[mf.params].head;
                        while pcell >= 0 {
                            let ptok = cg_p_params[cg_cells[pcell].val];
                            let puid = cg_scope_bind(fscope, ptok);
                            if cgen_had_error {
                                cgen_current_class = saved_class;
                                return NO_ID;
                            }
                            let pid = cg_alloc_param(ptok, puid);
                            cg_list_push(rparams, pid);
                            pcell = cg_cells[pcell].next;
                        }
                        let rbody = cg_new_list();
                        cg_resolve_list(fscope, mf.body, rbody);
                        cgen_current_class = saved_class;
                        if cgen_had_error { return NO_ID; }
                        cg_add_constant(scope_fid, mf.name);
                        if cgen_had_error { return NO_ID; }
                        let is_init = mf.name.len == 4 && cg_tok_text(mf.name) == "init";
                        let mid2 = cg_alloc_rmethod(RMethod {
                            name:           mf.name,
                            func_id:        fid,
                            this_uid:       this_uid,
                            is_initializer: is_init,
                            params:         rparams,
                            body:           rbody,
                        });
                        cg_list_push(methods_out, mid2);
                    },
                    _ => {},
                }
                mcell = cg_cells[mcell].next;
            }
            if has_super {
                cg_local_counts[scope_fid] -= 1;
            }
            return cg_alloc_rstmt(RStmt.Class {
                name:        c.name,
                uid:         uid,
                super_expr:  super_expr,
                super_token: super_tok,
                super_uid:   super_uid,
                methods:     methods_out,
            });
        },
        Expression e => {
            let x = cg_resolve_expr(sid, e.expr);
            if cgen_had_error { return NO_ID; }
            return cg_alloc_rstmt(RStmt.Expression { expr: x });
        },
        Function f => {
            let uid = cg_scope_reuse_or_bind(sid, f.name);
            if cgen_had_error { return NO_ID; }
            if cg_uid_is_global(uid) {
                cg_add_constant(scope_fid, f.name);
                if cgen_had_error { return NO_ID; }
            }
            let fid = cg_begin_function(scope_fid);
            let fscope = cg_new_scope(sid, fid);
            let rparams = cg_new_list();
            var cell = cg_lists[f.params].head;
            while cell >= 0 {
                let ptok = cg_p_params[cg_cells[cell].val];
                let puid = cg_scope_bind(fscope, ptok);
                if cgen_had_error { return NO_ID; }
                let pid = cg_alloc_param(ptok, puid);
                cg_list_push(rparams, pid);
                cell = cg_cells[cell].next;
            }
            let rbody = cg_new_list();
            cg_resolve_list(fscope, f.body, rbody);
            if cgen_had_error { return NO_ID; }
            cg_add_constant(scope_fid, f.name);
            if cgen_had_error { return NO_ID; }
            return cg_alloc_rstmt(RStmt.FunDecl {
                name:   f.name,
                params: rparams,
                body:   rbody,
                uid:    uid,
                fid:    fid,
            });
        },
        If i => {
            let cond = cg_resolve_expr(sid, i.cond);
            if cgen_had_error { return NO_ID; }
            let then_b = cg_resolve_branch(sid, i.then_branch);
            if cgen_had_error { return NO_ID; }
            var else_b = NO_ID;
            if i.else_branch >= 0 {
                else_b = cg_resolve_branch(sid, i.else_branch);
                if cgen_had_error { return NO_ID; }
            }
            return cg_alloc_rstmt(RStmt.If {
                cond:        cond,
                then_branch: then_b,
                else_branch: else_b,
            });
        },
        Print p => {
            let x = cg_resolve_expr(sid, p.expr);
            if cgen_had_error { return NO_ID; }
            return cg_alloc_rstmt(RStmt.Print { expr: x });
        },
        Return r => {
            var v = NO_ID;
            if r.value >= 0 {
                v = cg_resolve_expr(sid, r.value);
                if cgen_had_error { return NO_ID; }
            }
            return cg_alloc_rstmt(RStmt.Return { value: v });
        },
        Var v => {
            if cg_scopes[sid].script_direct {
                cg_add_constant(scope_fid, v.name);
                if cgen_had_error { return NO_ID; }
                var init = NO_ID;
                if v.init >= 0 {
                    init = cg_resolve_expr(sid, v.init);
                    if cgen_had_error { return NO_ID; }
                }
                let uid = cg_scope_bind(sid, v.name);
                if cgen_had_error { return NO_ID; }
                return cg_alloc_rstmt(RStmt.VarDecl { name: v.name, init: init, uid: uid });
            }
            let uid = cg_scope_bind(sid, v.name);
            if cgen_had_error { return NO_ID; }
            var init = NO_ID;
            if v.init >= 0 {
                init = cg_resolve_expr(sid, v.init);
                if cgen_had_error { return NO_ID; }
                if cg_init_uses_uid(init, uid) {
                    cgen_error_at(v.name, "Can't read local variable in its own initializer.");
                    return NO_ID;
                }
            }
            return cg_alloc_rstmt(RStmt.VarDecl { name: v.name, init: init, uid: uid });
        },
        While w => {
            let cond = cg_resolve_expr(sid, w.cond);
            if cgen_had_error { return NO_ID; }
            let b = cg_resolve_branch(sid, w.body);
            if cgen_had_error { return NO_ID; }
            if !cg_check_loop_limits(cond, b, w.end, w.header_end,
                                     w.had_condition, w.had_increment) {
                return NO_ID;
            }
            let pre = cg_new_list();
            return cg_alloc_rstmt(RStmt.While { cond: cond, body: b, pre: pre });
        },
    }
    return NO_ID;
}

recursive fn cg_resolve_list(sid: i32, stmts_lid: i32, out_lid: i32) {
    var c = cg_lists[stmts_lid].head;
    while c >= 0 {
        let s = cg_resolve_stmt(sid, cg_cells[c].val);
        if cgen_had_error { return; }
        cg_list_push(out_lid, s);
        c = cg_cells[c].next;
    }
}

fn cg_check_program(root: i32) {
    let ctx = CheckCtx { .. };
    var c = cg_lists[root].head;
    while c >= 0 {
        cg_check_stmt(cg_cells[c].val, ctx);
        c = cg_cells[c].next;
    }
}

fn cg_resolve_program(root: i32) -> i32 {
    cgen_current_class = -1;
    cgen_clock_declared = false;
    cgen_func_count = 0;
    cg_func_parent_count = 0;
    cg_const_counts.clear();
    cg_local_counts.clear();
    cg_upval_lids.clear();
    cg_const_counts.push(0);
    cg_local_counts.push(1);
    cg_upval_lids.push(-1);

    // Predefine clock as a script global.
    let clock_tok = Tok {
        kind:  TK_IDENTIFIER,
        start: syn_clock_start,
        len:   5,
        line:  1,
    };
    cg_new_scope(-1, 0);
    let top: i32 = 0;
    cg_scopes[top].script_direct = true;
    cgen_clock_uid = cg_new_uid(0, clock_tok, true);
    cg_scope_add(top, clock_tok.start, clock_tok.len, cgen_clock_uid);

    // Script globals are one slot per name: predeclare every top-level
    // variable and function so references resolve to runtime-checked shared
    // globals regardless of declaration order or redefinition.
    var c = cg_lists[root].head;
    while c >= 0 {
        let stmt_id = cg_cells[c].val;
        match cg_p_stmts[stmt_id] {
            Function f => {
                if cg_scope_bind(top, f.name) == cgen_clock_uid {
                    cgen_clock_declared = true;
                }
            },
            Var v => {
                if cg_scope_bind(top, v.name) == cgen_clock_uid {
                    cgen_clock_declared = true;
                }
            },
            _ => {},
        }
        if cgen_had_error { return NO_ID; }
        c = cg_cells[c].next;
    }

    let resolved = cg_new_list();
    cg_resolve_list(top, root, resolved);
    return resolved;
}

// lower-logical pass: turns logical operators into temp + If and spills
// effectful operands left-to-right so C evaluation order matches Lox.

recursive fn cg_expr_has_effect(eid: i32) -> bool {
    match cg_r_exprs[eid] {
        Literal _ => { return false; },
        Var _ => { return false; },
        Assign _ => { return true; },
        Binary b => {
            if cg_expr_has_effect(b.left) { return true; }
            return cg_expr_has_effect(b.right);
        },
        Grouping g => { return cg_expr_has_effect(g.expr); },
        Logical _ => { return true; },
        Unary u => { return cg_expr_has_effect(u.operand); },
        Call _ => { return true; },
        Get _ => { return true; },
        Set _ => { return true; },
        Invoke _ => { return true; },
        Super _ => { return true; },
        SuperInvoke _ => { return true; },
    }
}

recursive fn cg_expr_may_abort(eid: i32) -> bool {
    match cg_r_exprs[eid] {
        Literal _ => { return false; },
        Var v => { return v.uid < 0 || cg_uid_is_global(v.uid); },
        Assign _ => { return true; },
        Binary b => {
            if b.op.kind == TK_EQUAL_EQUAL || b.op.kind == TK_BANG_EQUAL {
                if cg_expr_may_abort(b.left) { return true; }
                return cg_expr_may_abort(b.right);
            }
            return true;
        },
        Grouping g => { return cg_expr_may_abort(g.expr); },
        Logical _ => { return true; },
        Unary u => {
            if u.op.kind == TK_MINUS { return true; }
            return cg_expr_may_abort(u.operand);
        },
        Call _ => { return true; },
        Get _ => { return true; },
        Set _ => { return true; },
        Invoke _ => { return true; },
        Super _ => { return true; },
        SuperInvoke _ => { return true; },
    }
}

fn cg_spill_to_tmp(pre: i32, eid: i32, line: i32) -> i32 {
    let tt = cg_tmp_token(line);
    let tmp = cg_new_uid(-1, tt, false);
    let decl = cg_alloc_rstmt(RStmt.VarDecl { name: tt, init: eid, uid: tmp });
    cg_list_push(pre, decl);
    return cg_alloc_rexpr(RExpr.Var { name: tt, uid: tmp });
}

recursive fn cg_lower_expr(eid: i32, pre: i32) -> i32 {
    if cgen_had_error { return NO_ID; }
    match cg_r_exprs[eid] {
        Literal _ => { return eid; },
        Var _ => { return eid; },
        Assign a => {
            let v = cg_lower_expr(a.value, pre);
            if cgen_had_error { return NO_ID; }
            return cg_alloc_rexpr(RExpr.Assign { name: a.name, uid: a.uid, value: v });
        },
        Binary b => {
            let op_tok = b.op;
            let l = cg_lower_expr(b.left, pre);
            if cgen_had_error { return NO_ID; }
            var le = l;
            var l_spilled = false;
            if cg_expr_has_effect(le) {
                le = cg_spill_to_tmp(pre, le, op_tok.line);
                l_spilled = true;
            }
            let rpre = cg_new_list();
            let r = cg_lower_expr(b.right, rpre);
            if cgen_had_error { return NO_ID; }
            if !l_spilled &&
               (cg_list_len(rpre) > 0 || cg_expr_has_effect(r) ||
                cg_expr_may_abort(r)) {
                le = cg_spill_to_tmp(pre, l, op_tok.line);
            }
            cg_list_append_all(pre, rpre);
            var re = r;
            if cg_expr_has_effect(re) {
                re = cg_spill_to_tmp(pre, re, op_tok.line);
            }
            return cg_alloc_rexpr(RExpr.Binary { op: op_tok, left: le, right: re });
        },
        Grouping g => {
            let x = cg_lower_expr(g.expr, pre);
            if cgen_had_error { return NO_ID; }
            return cg_alloc_rexpr(RExpr.Grouping { expr: x });
        },
        Logical l => {
            let op_tok = l.op;
            let line = op_tok.line;
            let left = cg_lower_expr(l.left, pre);
            if cgen_had_error { return NO_ID; }
            let tt = cg_tmp_token(line);
            let tmp = cg_new_uid(-1, tt, false);
            let decl = cg_alloc_rstmt(RStmt.VarDecl { name: tt, init: left, uid: tmp });
            cg_list_push(pre, decl);
            let then_body = cg_new_list();
            let right = cg_lower_expr(l.right, then_body);
            if cgen_had_error { return NO_ID; }
            let tref = cg_alloc_rexpr(RExpr.Var { name: tt, uid: tmp });
            var test = tref;
            if op_tok.kind != TK_AND {
                test = cg_alloc_rexpr(RExpr.Unary { op: cg_bang_token(line), operand: tref });
            }
            let assign = cg_alloc_rexpr(RExpr.Assign { name: tt, uid: tmp, value: right });
            let assign_stmt = cg_alloc_rstmt(RStmt.Expression { expr: assign });
            cg_list_push(then_body, assign_stmt);
            let then_block = cg_alloc_rstmt(RStmt.Block { stmts: then_body });
            let if_stmt = cg_alloc_rstmt(RStmt.If {
                cond:        test,
                then_branch: then_block,
                else_branch: NO_ID,
            });
            cg_list_push(pre, if_stmt);
            return cg_alloc_rexpr(RExpr.Var { name: tt, uid: tmp });
        },
        Unary u => {
            let x = cg_lower_expr(u.operand, pre);
            if cgen_had_error { return NO_ID; }
            return cg_alloc_rexpr(RExpr.Unary { op: u.op, operand: x });
        },
        Call c => {
            let paren_tok = c.paren;
            let pres_lid = cg_new_list();
            let exprs_lid = cg_new_list();
            let cpre = cg_new_list();
            let ce0 = cg_lower_expr(c.callee, cpre);
            if cgen_had_error { return NO_ID; }
            cg_list_push(pres_lid, cpre);
            cg_list_push(exprs_lid, ce0);
            var cell = cg_lists[c.args].head;
            while cell >= 0 {
                let apre = cg_new_list();
                let a = cg_lower_expr(cg_cells[cell].val, apre);
                if cgen_had_error { return NO_ID; }
                cg_list_push(pres_lid, apre);
                cg_list_push(exprs_lid, a);
                cell = cg_cells[cell].next;
            }
            let merged = cg_new_list();
            var pcell = cg_lists[pres_lid].head;
            var ecell = cg_lists[exprs_lid].head;
            while ecell >= 0 {
                cg_list_append_all(pre, cg_cells[pcell].val);
                var ne = cg_cells[ecell].val;
                var later = false;
                var lc = cg_cells[ecell].next;
                var lpc = cg_cells[pcell].next;
                while lc >= 0 {
                    if cg_list_len(cg_cells[lpc].val) > 0 ||
                       cg_expr_has_effect(cg_cells[lc].val) ||
                       cg_expr_may_abort(cg_cells[lc].val) {
                        later = true;
                        break;
                    }
                    lc = cg_cells[lc].next;
                    lpc = cg_cells[lpc].next;
                }
                if cg_expr_has_effect(ne) || later {
                    ne = cg_spill_to_tmp(pre, ne, paren_tok.line);
                }
                cg_list_push(merged, ne);
                pcell = cg_cells[pcell].next;
                ecell = cg_cells[ecell].next;
            }
            let mid = cg_lists[merged].head;
            let ce = cg_cells[mid].val;
            let rargs = cg_new_list();
            var acell = cg_cells[mid].next;
            while acell >= 0 {
                cg_list_push(rargs, cg_cells[acell].val);
                acell = cg_cells[acell].next;
            }
            return cg_alloc_rexpr(RExpr.Call { paren: paren_tok, callee: ce, args: rargs });
        },
        Get g => {
            let o = cg_lower_expr(g.object, pre);
            if cgen_had_error { return NO_ID; }
            return cg_alloc_rexpr(RExpr.Get { name: g.name, object: o });
        },
        Set s => {
            let o = cg_lower_expr(s.object, pre);
            if cgen_had_error { return NO_ID; }
            let obj_expr = cg_spill_to_tmp(pre, o, s.name.line);
            let vpre = cg_new_list();
            let v = cg_lower_expr(s.value, vpre);
            if cgen_had_error { return NO_ID; }
            cg_list_append_all(pre, vpre);
            return cg_alloc_rexpr(RExpr.Set {
                name: s.name, object: obj_expr, value: v, line: s.line,
            });
        },
        Invoke inv => {
            let paren_tok = inv.paren;
            let pres_lid = cg_new_list();
            let exprs_lid = cg_new_list();
            let rpre = cg_new_list();
            let recv = cg_lower_expr(inv.object, rpre);
            if cgen_had_error { return NO_ID; }
            cg_list_push(pres_lid, rpre);
            cg_list_push(exprs_lid, recv);
            var cell = cg_lists[inv.args].head;
            while cell >= 0 {
                let apre = cg_new_list();
                let a = cg_lower_expr(cg_cells[cell].val, apre);
                if cgen_had_error { return NO_ID; }
                cg_list_push(pres_lid, apre);
                cg_list_push(exprs_lid, a);
                cell = cg_cells[cell].next;
            }
            let merged = cg_new_list();
            var pcell = cg_lists[pres_lid].head;
            var ecell = cg_lists[exprs_lid].head;
            while ecell >= 0 {
                cg_list_append_all(pre, cg_cells[pcell].val);
                var ne = cg_cells[ecell].val;
                var later = false;
                var lc = cg_cells[ecell].next;
                var lpc = cg_cells[pcell].next;
                while lc >= 0 {
                    if cg_list_len(cg_cells[lpc].val) > 0 ||
                       cg_expr_has_effect(cg_cells[lc].val) ||
                       cg_expr_may_abort(cg_cells[lc].val) {
                        later = true;
                        break;
                    }
                    lc = cg_cells[lc].next;
                    lpc = cg_cells[lpc].next;
                }
                if cg_expr_has_effect(ne) || later {
                    ne = cg_spill_to_tmp(pre, ne, paren_tok.line);
                }
                cg_list_push(merged, ne);
                pcell = cg_cells[pcell].next;
                ecell = cg_cells[ecell].next;
            }
            let mid = cg_lists[merged].head;
            let receiver = cg_cells[mid].val;
            let rargs = cg_new_list();
            var acell = cg_cells[mid].next;
            while acell >= 0 {
                cg_list_push(rargs, cg_cells[acell].val);
                acell = cg_cells[acell].next;
            }
            return cg_alloc_rexpr(RExpr.Invoke {
                name:   inv.name,
                paren:  paren_tok,
                object: receiver,
                args:   rargs,
            });
        },
        Super _ => { return eid; },
        SuperInvoke inv => {
            let paren_tok = inv.paren;
            let pres_lid = cg_new_list();
            let exprs_lid = cg_new_list();
            var cell = cg_lists[inv.args].head;
            while cell >= 0 {
                let apre = cg_new_list();
                let a = cg_lower_expr(cg_cells[cell].val, apre);
                if cgen_had_error { return NO_ID; }
                cg_list_push(pres_lid, apre);
                cg_list_push(exprs_lid, a);
                cell = cg_cells[cell].next;
            }
            let rargs = cg_new_list();
            var pcell = cg_lists[pres_lid].head;
            var ecell = cg_lists[exprs_lid].head;
            while ecell >= 0 {
                cg_list_append_all(pre, cg_cells[pcell].val);
                var ne = cg_cells[ecell].val;
                var later = false;
                var lc = cg_cells[ecell].next;
                var lpc = cg_cells[pcell].next;
                while lc >= 0 {
                    if cg_list_len(cg_cells[lpc].val) > 0 ||
                       cg_expr_has_effect(cg_cells[lc].val) ||
                       cg_expr_may_abort(cg_cells[lc].val) {
                        later = true;
                        break;
                    }
                    lc = cg_cells[lc].next;
                    lpc = cg_cells[lpc].next;
                }
                if cg_expr_has_effect(ne) || later {
                    ne = cg_spill_to_tmp(pre, ne, paren_tok.line);
                }
                cg_list_push(rargs, ne);
                pcell = cg_cells[pcell].next;
                ecell = cg_cells[ecell].next;
            }
            return cg_alloc_rexpr(RExpr.SuperInvoke {
                keyword:   inv.keyword,
                method:    inv.method,
                paren:     paren_tok,
                this_uid:  inv.this_uid,
                super_uid: inv.super_uid,
                args:      rargs,
            });
        },
    }
}

recursive fn cg_lower_body(stmts_lid: i32, out_lid: i32) {
    var c = cg_lists[stmts_lid].head;
    while c >= 0 {
        cg_lower_stmt(cg_cells[c].val, out_lid);
        if cgen_had_error { return; }
        c = cg_cells[c].next;
    }
}

recursive fn cg_lower_stmt(stmt_id: i32, out: i32) {
    if cgen_had_error { return; }
    match cg_r_stmts[stmt_id] {
        Block b => {
            let body = cg_new_list();
            cg_lower_body(b.stmts, body);
            if cgen_had_error { return; }
            cg_list_push(out, cg_alloc_rstmt(RStmt.Block { stmts: body }));
        },
        Class c => {
            var lowered_super = NO_ID;
            if c.super_expr >= 0 {
                let spre = cg_new_list();
                lowered_super = cg_lower_expr(c.super_expr, spre);
                if cgen_had_error { return; }
                cg_list_append_all(out, spre);
            }
            let new_methods = cg_new_list();
            var mcell = cg_lists[c.methods].head;
            while mcell >= 0 {
                let m = cg_r_methods[cg_cells[mcell].val];
                let mbody = cg_new_list();
                cg_lower_body(m.body, mbody);
                if cgen_had_error { return; }
                let nm = cg_alloc_rmethod(RMethod {
                    name:           m.name,
                    func_id:        m.func_id,
                    this_uid:       m.this_uid,
                    is_initializer: m.is_initializer,
                    params:         m.params,
                    body:           mbody,
                });
                cg_list_push(new_methods, nm);
                mcell = cg_cells[mcell].next;
            }
            cg_list_push(out, cg_alloc_rstmt(RStmt.Class {
                name:        c.name,
                uid:         c.uid,
                super_expr:  lowered_super,
                super_token: c.super_token,
                super_uid:   c.super_uid,
                methods:     new_methods,
            }));
        },
        Expression e => {
            let pre = cg_new_list();
            let x = cg_lower_expr(e.expr, pre);
            if cgen_had_error { return; }
            cg_list_append_all(out, pre);
            cg_list_push(out, cg_alloc_rstmt(RStmt.Expression { expr: x }));
        },
        FunDecl f => {
            let rbody = cg_new_list();
            cg_lower_body(f.body, rbody);
            if cgen_had_error { return; }
            cg_list_push(out, cg_alloc_rstmt(RStmt.FunDecl {
                name:   f.name,
                params: f.params,
                body:   rbody,
                uid:    f.uid,
                fid:    f.fid,
            }));
        },
        If i => {
            let cpre = cg_new_list();
            let cond = cg_lower_expr(i.cond, cpre);
            if cgen_had_error { return; }
            let tb = cg_new_list();
            cg_lower_stmt(i.then_branch, tb);
            if cgen_had_error { return; }
            var else_b = NO_ID;
            if i.else_branch >= 0 {
                let eb = cg_new_list();
                cg_lower_stmt(i.else_branch, eb);
                if cgen_had_error { return; }
                else_b = cg_alloc_rstmt(RStmt.Block { stmts: eb });
            }
            cg_list_append_all(out, cpre);
            let then_block = cg_alloc_rstmt(RStmt.Block { stmts: tb });
            cg_list_push(out, cg_alloc_rstmt(RStmt.If {
                cond:        cond,
                then_branch: then_block,
                else_branch: else_b,
            }));
        },
        Print p => {
            let pre = cg_new_list();
            let x = cg_lower_expr(p.expr, pre);
            if cgen_had_error { return; }
            cg_list_append_all(out, pre);
            cg_list_push(out, cg_alloc_rstmt(RStmt.Print { expr: x }));
        },
        Return r => {
            if r.value < 0 {
                cg_list_push(out, stmt_id);
            } else {
                let pre = cg_new_list();
                let x = cg_lower_expr(r.value, pre);
                if cgen_had_error { return; }
                cg_list_append_all(out, pre);
                cg_list_push(out, cg_alloc_rstmt(RStmt.Return { value: x }));
            }
        },
        VarDecl v => {
            if v.init < 0 {
                cg_list_push(out, stmt_id);
            } else {
                let pre = cg_new_list();
                let x = cg_lower_expr(v.init, pre);
                if cgen_had_error { return; }
                cg_list_append_all(out, pre);
                cg_list_push(out, cg_alloc_rstmt(RStmt.VarDecl { name: v.name, init: x, uid: v.uid }));
            }
        },
        While w => {
            let cpre = cg_new_list();
            let cond = cg_lower_expr(w.cond, cpre);
            if cgen_had_error { return; }
            let bb = cg_new_list();
            cg_lower_stmt(w.body, bb);
            if cgen_had_error { return; }
            let body_block = cg_alloc_rstmt(RStmt.Block { stmts: bb });
            cg_list_push(out, cg_alloc_rstmt(RStmt.While {
                cond: cond,
                body: body_block,
                pre:  cpre,
            }));
        },
    }
}

fn cg_lower_program(resolved: i32) -> i32 {
    let flat = cg_new_list();
    cg_lower_body(resolved, flat);
    return flat;
}

// emit-c pass: streams C text into cgen_out from the lowered IR.

var cg_env_lists: i32[>..] = [];
var cg_env_count: i32      = 0;

fn cg_release_file() {
    cg_env_lists.clear();
    cg_env_count = 0;
    cg_reset_all();
}

fn cg_in_subtree(f: i32, root: i32) -> bool {
    var x = f;
    while x != root && x > 0 {
        x = cg_func_parent[x - 1];
    }
    return x == root;
}

fn cg_build_envs() {
    cg_env_count = cgen_func_count;
    var fid: i32 = 1;
    while fid <= cgen_func_count {
        let lid = cg_new_list();
        if fid - 1 < cg_env_lists.len {
            cg_env_lists[fid - 1] = lid;
        } else {
            cg_env_lists.push(lid);
        }
        var i: i64 = 0;
        while i < cg_use_count {
            let use = cg_uses[i];
            let uid = use.uid;
            let user = use.user;
            if uid > 0 && cg_in_subtree(user, fid) && !cg_uid_is_global(uid) &&
               !cg_in_subtree(cg_uid_func(uid), fid) {
                var seen = false;
                var c = cg_lists[lid].head;
                while c >= 0 {
                    if cg_cells[c].val == uid { seen = true; break; }
                    c = cg_cells[c].next;
                }
                if !seen { cg_list_push(lid, uid); }
            }
            i += 1;
        }
        fid += 1;
    }
}

fn cg_env_index(func_id: i32, uid: i32) -> i32 {
    if func_id < 1 || func_id > cg_env_count { return -1; }
    let lid = cg_env_lists[func_id - 1];
    var idx: i32 = 0;
    var c = cg_lists[lid].head;
    while c >= 0 {
        if cg_cells[c].val == uid { return idx; }
        idx += 1;
        c = cg_cells[c].next;
    }
    return -1;
}

fn cg_env_count_of(func_id: i32) -> i32 {
    if func_id < 1 || func_id > cg_env_count { return 0; }
    let lid = cg_env_lists[func_id - 1];
    return cg_list_len(lid);
}

fn cg_env_uid_at(func_id: i32, k: i32) -> i32 {
    let lid = cg_env_lists[func_id - 1];
    var idx: i32 = 0;
    var c = cg_lists[lid].head;
    while c >= 0 {
        if idx == k { return cg_cells[c].val; }
        idx += 1;
        c = cg_cells[c].next;
    }
    return -1;
}

// --- names and literals --------------------------------------------------

fn cg_emit_name(tok: Tok, uid: i32) {
    if cg_is_tmp(tok) {
        out_str("_lox_t");
        out_int(uid);
        return;
    }
    out_str("_lox_");
    out_str(cg_tok_text(tok));
    out_str("_");
    out_int(uid);
}

fn cg_emit_dname(tok: Tok, uid: i32) {
    out_str("_lox_def_");
    out_str(cg_tok_text(tok));
    out_str("_");
    out_int(uid);
}

fn cg_emit_cstring_slice(s: const u8[:]) {
    out_str("\"");
    var i: i64 = 0;
    while i < s.len {
        let c = s[i] as i32;
        if c == '"' {
            out_str("\\\"");
        } else if c == '\\' {
            out_str("\\\\");
        } else if c == '\n' {
            out_str("\\n");
        } else if c >= 0x20 && c <= 0x7e {
            cgen_out.push(c as u8);
        } else {
            out_str("\\");
            cgen_out.push(('0' + ((c >> 6) & 7)) as u8);
            cgen_out.push(('0' + ((c >> 3) & 7)) as u8);
            cgen_out.push(('0' + (c & 7)) as u8);
        }
        i += 1;
    }
    out_str("\"");
    cg_maybe_flush();
}

fn cg_emit_cstring_tok(tok: Tok) {
    cg_emit_cstring_slice(cg_tok_text(tok));
}

fn cg_emit_literal(lit: Lit) {
    match lit {
        Nil => { out_str("NIL_VAL"); },
        Bool b => {
            if b.value {
                out_str("BOOL_VAL(true)");
            } else {
                out_str("BOOL_VAL(false)");
            }
        },
        Num n => {
            out_str("NUMBER_VAL(");
            let text = cg_tok_text(n.tok);
            out_str(text);
            var has_dot = false;
            var i: i64 = 0;
            while i < text.len {
                if text[i] == '.' { has_dot = true; break; }
                i += 1;
            }
            if !has_dot { out_str(".0"); }
            out_str(")");
        },
        Str s => {
            let tok = s.tok;
            let content = source_store[tok.start + 1..tok.start + tok.len - 1];
            out_str("lox_string(");
            cg_emit_cstring_slice(content);
            out_str(", ");
            out_i64(content.len);
            out_str(")");
        },
    }
}

fn cg_emit_var_read(tok: Tok, uid: i32) {
    if uid < 0 {
        out_str("lox_undefined(");
        cg_emit_cstring_tok(tok);
        out_str(", ");
        out_int(tok.line);
        out_str(")");
        return;
    }
    if cg_uid_is_global(uid) {
        out_str("(");
        cg_emit_dname(tok, uid);
        out_str(" ? ");
        cg_emit_name(tok, uid);
        out_str(" : lox_undefined(");
        cg_emit_cstring_tok(tok);
        out_str(", ");
        out_int(tok.line);
        out_str("))");
        return;
    }
    if cg_is_tmp(tok) {
        cg_emit_name(tok, uid);
        return;
    }
    if cg_uid_func(uid) == cgen_emit_func {
        if cg_uid_is_boxed(uid) {
            cg_emit_name(tok, uid);
            out_str("->value");
        } else {
            cg_emit_name(tok, uid);
        }
        return;
    }
    let k = cg_env_index(cgen_emit_func, uid);
    if k < 0 {
        cgen_error(tok.line, "internal: missing upvalue");
        return;
    }
    out_str("(*self->upvalues[");
    out_int(k);
    out_str("])");
}

fn cg_emit_uid_read(uid: i32) {
    let tok = cg_uid_tok(uid);
    cg_emit_var_read(tok, uid);
}

fn cg_emit_cell_ptr(uid: i32) {
    let tok = cg_uid_tok(uid);
    if cg_uid_func(uid) == cgen_emit_func {
        out_str("&");
        cg_emit_name(tok, uid);
        out_str("->value");
        return;
    }
    let k = cg_env_index(cgen_emit_func, uid);
    if k < 0 {
        cgen_error(tok.line, "internal: missing upvalue");
        return;
    }
    out_str("self->upvalues[");
    out_int(k);
    out_str("]");
}

recursive fn cg_emit_assign_part(tok: Tok, uid: i32, rhs: i32) {
    if uid < 0 {
        out_str("(");
        cg_emit_expr(rhs);
        out_str(", lox_undefined(");
        cg_emit_cstring_tok(tok);
        out_str(", ");
        out_int(tok.line);
        out_str("))");
        return;
    }
    if cg_uid_is_global(uid) {
        out_str("lox_setglobal(&");
        cg_emit_name(tok, uid);
        out_str(", &");
        cg_emit_dname(tok, uid);
        out_str(", ");
        cg_emit_cstring_tok(tok);
        out_str(", ");
        out_int(tok.line);
        out_str(", ");
        cg_emit_expr(rhs);
        out_str(")");
        return;
    }
    if cg_is_tmp(tok) || cg_uid_func(uid) == cgen_emit_func {
        out_str("(");
        if cg_uid_is_boxed(uid) && !cg_is_tmp(tok) {
            cg_emit_name(tok, uid);
            out_str("->value = ");
        } else {
            cg_emit_name(tok, uid);
            out_str(" = ");
        }
        cg_emit_expr(rhs);
        out_str(")");
        return;
    }
    let k = cg_env_index(cgen_emit_func, uid);
    if k < 0 {
        cgen_error(tok.line, "internal: missing upvalue");
        return;
    }
    out_str("((*self->upvalues[");
    out_int(k);
    out_str("]) = ");
    cg_emit_expr(rhs);
    out_str(")");
}

recursive fn cg_emit_binary(op: Tok, l: i32, r: i32) {
    if op.kind == TK_BANG_EQUAL {
        out_str("lox_not(lox_equal(");
        cg_emit_expr(l);
        out_str(", ");
        cg_emit_expr(r);
        out_str("))");
        return;
    }
    if op.kind == TK_GREATER_EQUAL {
        out_str("lox_not(lox_less(");
        cg_emit_expr(l);
        out_str(", ");
        cg_emit_expr(r);
        out_str(", ");
        out_int(op.line);
        out_str("))");
        return;
    }
    if op.kind == TK_LESS_EQUAL {
        out_str("lox_not(lox_greater(");
        cg_emit_expr(l);
        out_str(", ");
        cg_emit_expr(r);
        out_str(", ");
        out_int(op.line);
        out_str("))");
        return;
    }
    var helper: const u8[:] = "";
    var needs_line = true;
    if op.kind == TK_PLUS {
        helper = "lox_add";
    } else if op.kind == TK_MINUS {
        helper = "lox_sub";
    } else if op.kind == TK_STAR {
        helper = "lox_mul";
    } else if op.kind == TK_SLASH {
        helper = "lox_div";
    } else if op.kind == TK_EQUAL_EQUAL {
        helper = "lox_equal";
        needs_line = false;
    } else if op.kind == TK_GREATER {
        helper = "lox_greater";
    } else if op.kind == TK_LESS {
        helper = "lox_less";
    } else {
        cgen_error(op.line, "internal: bad binary operator");
        return;
    }
    out_str(helper);
    out_str("(");
    cg_emit_expr(l);
    out_str(", ");
    cg_emit_expr(r);
    if needs_line {
        out_str(", ");
        out_int(op.line);
    }
    out_str(")");
}

recursive fn cg_emit_expr(eid: i32) {
    if cgen_had_error { return; }
    match cg_r_exprs[eid] {
        Literal l => { cg_emit_literal(l.lit); },
        Var v => { cg_emit_var_read(v.name, v.uid); },
        Assign a => { cg_emit_assign_part(a.name, a.uid, a.value); },
        Binary b => { cg_emit_binary(b.op, b.left, b.right); },
        Grouping g => {
            out_str("(");
            cg_emit_expr(g.expr);
            out_str(")");
        },
        Logical l => {
            cgen_error(l.op.line, "internal: unlowered logical operator");
        },
        Unary u => {
            let op = u.op;
            if op.kind == TK_BANG {
                out_str("lox_not(");
                cg_emit_expr(u.operand);
                out_str(")");
            } else if op.kind == TK_MINUS {
                out_str("lox_negate(");
                cg_emit_expr(u.operand);
                out_str(", ");
                out_int(op.line);
                out_str(")");
            } else {
                cgen_error(op.line, "internal: bad unary operator");
            }
        },
        Call c => {
            let paren = c.paren;
            let nargs = cg_list_len(c.args);
            out_str("lox_call(");
            cg_emit_expr(c.callee);
            if nargs == 0 {
                out_str(", (Value*)0, 0, ");
                out_int(paren.line);
                out_str(")");
            } else {
                out_str(", (Value[]){");
                var first = true;
                var cell = cg_lists[c.args].head;
                while cell >= 0 {
                    if !first { out_str(", "); }
                    first = false;
                    cg_emit_expr(cg_cells[cell].val);
                    if cgen_had_error { return; }
                    cell = cg_cells[cell].next;
                }
                out_str("}, ");
                out_int(nargs);
                out_str(", ");
                out_int(paren.line);
                out_str(")");
            }
        },
        Get g => {
            out_str("lox_get_property(");
            cg_emit_expr(g.object);
            out_str(", ");
            cg_emit_cstring_tok(g.name);
            out_str(", ");
            out_int(g.name.len as i32);
            out_str(", ");
            out_int(g.name.line);
            out_str(")");
        },
        Set s => {
            out_str("lox_set_property(");
            cg_emit_expr(s.object);
            out_str(", ");
            cg_emit_cstring_tok(s.name);
            out_str(", ");
            out_int(s.name.len as i32);
            out_str(", ");
            cg_emit_expr(s.value);
            out_str(", ");
            out_int(s.line);
            out_str(")");
        },
        Invoke inv => {
            let nargs = cg_list_len(inv.args);
            out_str("lox_invoke(");
            cg_emit_expr(inv.object);
            out_str(", ");
            cg_emit_cstring_tok(inv.name);
            out_str(", ");
            out_int(inv.name.len as i32);
            out_str(", ");
            if nargs == 0 {
                out_str("(Value*)0, 0, ");
            } else {
                out_str("(Value[]){");
                var first = true;
                var cell = cg_lists[inv.args].head;
                while cell >= 0 {
                    if !first { out_str(", "); }
                    first = false;
                    cg_emit_expr(cg_cells[cell].val);
                    if cgen_had_error { return; }
                    cell = cg_cells[cell].next;
                }
                out_str("}, ");
                out_int(nargs);
                out_str(", ");
            }
            out_int(inv.paren.line);
            out_str(")");
        },
        Super s => {
            out_str("lox_super_get(");
            cg_emit_uid_read(s.this_uid);
            out_str(", ");
            cg_emit_uid_read(s.super_uid);
            out_str(", ");
            cg_emit_cstring_tok(s.method);
            out_str(", ");
            out_int(s.method.len as i32);
            out_str(", ");
            out_int(s.method.line);
            out_str(")");
        },
        SuperInvoke inv => {
            let nargs = cg_list_len(inv.args);
            out_str("lox_super_invoke(");
            cg_emit_uid_read(inv.this_uid);
            out_str(", ");
            cg_emit_uid_read(inv.super_uid);
            out_str(", ");
            cg_emit_cstring_tok(inv.method);
            out_str(", ");
            out_int(inv.method.len as i32);
            out_str(", ");
            if nargs == 0 {
                out_str("(Value*)0, 0, ");
            } else {
                out_str("(Value[]){");
                var first = true;
                var cell = cg_lists[inv.args].head;
                while cell >= 0 {
                    if !first { out_str(", "); }
                    first = false;
                    cg_emit_expr(cg_cells[cell].val);
                    if cgen_had_error { return; }
                    cell = cg_cells[cell].next;
                }
                out_str("}, ");
                out_int(nargs);
                out_str(", ");
            }
            out_int(inv.paren.line);
            out_str(")");
        },
    }
}

// --- statements ----------------------------------------------------------

recursive fn cg_emit_block_body(lid: i32, depth: i32) {
    out_str("{\n");
    var c = cg_lists[lid].head;
    while c >= 0 {
        cg_emit_stmt(cg_cells[c].val, depth + 1);
        if cgen_had_error { return; }
        out_str("\n");
        c = cg_cells[c].next;
    }
    out_indent(depth);
    out_str("}");
}

recursive fn cg_emit_branch(stmt_id: i32, depth: i32) {
    match cg_r_stmts[stmt_id] {
        Block b => { cg_emit_block_body(b.stmts, depth); },
        _ => { cg_emit_stmt(stmt_id, depth); },
    }
}

recursive fn cg_emit_fun_decl(name_tok: Tok, uid: i32, fid: i32, params_lid: i32, depth: i32) {
    let arity = cg_list_len(params_lid);
    let nup = cg_env_count_of(fid);
    let is_global = cg_uid_is_global(uid);
    let boxed = cg_uid_is_boxed(uid);

    out_indent(depth);
    if boxed && !is_global {
        out_str("LoxCell* ");
        cg_emit_name(name_tok, uid);
        out_str(" = lox_newcell(NIL_VAL);\n");
        out_indent(depth);
        out_str("(void)");
        cg_emit_name(name_tok, uid);
        out_str(";\n");
        out_indent(depth);
    }
    out_str("ObjCFun* _lox_cf_");
    out_int(fid);
    out_str(" = newCFun(\"");
    out_str(cg_tok_text(name_tok));
    out_str("\", ");
    out_i64(name_tok.len);
    out_str(", ");
    out_int(arity);
    out_str(", lox_fn_");
    out_int(fid);
    out_str(", ");
    out_int(nup);
    out_str(");\n");
    var k: i32 = 0;
    while k < nup {
        let cap = cg_env_uid_at(fid, k);
        out_indent(depth);
        out_str("_lox_cf_");
        out_int(fid);
        out_str("->upvalues[");
        out_int(k);
        out_str("] = ");
        cg_emit_cell_ptr(cap);
        if cgen_had_error { return; }
        out_str(";\n");
        k += 1;
    }
    out_indent(depth);
    if boxed {
        cg_emit_name(name_tok, uid);
        out_str("->value = OBJ_VAL(_lox_cf_");
        out_int(fid);
        out_str(");");
    } else if is_global {
        cg_emit_name(name_tok, uid);
        out_str(" = OBJ_VAL(_lox_cf_");
        out_int(fid);
        out_str(");\n");
        out_indent(depth);
        cg_emit_dname(name_tok, uid);
        out_str(" = true;");
    } else {
        out_str("Value ");
        cg_emit_name(name_tok, uid);
        out_str(" = OBJ_VAL(_lox_cf_");
        out_int(fid);
        out_str(");\n");
        out_indent(depth);
        out_str("(void)");
        cg_emit_name(name_tok, uid);
        out_str(";");
    }
}

fn cg_emit_class(name: Tok, uid: i32, super_expr: i32, super_tok: Tok,
                 super_uid: i32, methods: i32, depth: i32) {
    let is_global = cg_uid_is_global(uid);
    let boxed = cg_uid_is_boxed(uid);

    out_indent(depth);
    if is_global {
        cg_emit_name(name, uid);
        out_str(" = lox_class(");
        cg_emit_cstring_tok(name);
        out_str(", ");
        out_int(name.len as i32);
        out_str(");\n");
        out_indent(depth);
        cg_emit_dname(name, uid);
        out_str(" = true;");
    } else if boxed {
        out_str("LoxCell* ");
        cg_emit_name(name, uid);
        out_str(" = lox_newcell(lox_class(");
        cg_emit_cstring_tok(name);
        out_str(", ");
        out_int(name.len as i32);
        out_str("));\n");
        out_indent(depth);
        out_str("(void)");
        cg_emit_name(name, uid);
        out_str(";");
    } else {
        out_str("Value ");
        cg_emit_name(name, uid);
        out_str(" = lox_class(");
        cg_emit_cstring_tok(name);
        out_str(", ");
        out_int(name.len as i32);
        out_str(");\n");
        out_indent(depth);
        out_str("(void)");
        cg_emit_name(name, uid);
        out_str(";");
    }

    if super_expr >= 0 {
        out_str("\n");
        out_indent(depth);
        out_str("Value _lox_sv_");
        out_int(super_uid);
        out_str(" = ");
        cg_emit_expr(super_expr);
        if cgen_had_error { return; }
        out_str(";\n");
        out_indent(depth);
        out_str("(void)_lox_sv_");
        out_int(super_uid);
        out_str(";\n");
        out_indent(depth);
        out_str("lox_inherit(");
        cg_emit_var_read(name, uid);
        out_str(", _lox_sv_");
        out_int(super_uid);
        out_str(", ");
        out_int(super_tok.line);
        out_str(");");

        if cg_uid_is_boxed(super_uid) {
            let stok = cg_uid_tok(super_uid);
            out_str("\n");
            out_indent(depth);
            out_str("LoxCell* ");
            cg_emit_name(stok, super_uid);
            out_str(" = lox_newcell(_lox_sv_");
            out_int(super_uid);
            out_str(");\n");
            out_indent(depth);
            out_str("(void)");
            cg_emit_name(stok, super_uid);
            out_str(";");
        }
    }

    var mcell = cg_lists[methods].head;
    while mcell >= 0 {
        let m = cg_r_methods[cg_cells[mcell].val];
        let fid = m.func_id;
        let nup = cg_env_count_of(fid);
        out_str("\n");
        out_indent(depth);
        out_str("ObjCFun* _lox_cf_");
        out_int(fid);
        out_str(" = newCFun(");
        cg_emit_cstring_tok(m.name);
        out_str(", ");
        out_int(m.name.len as i32);
        out_str(", ");
        out_int(cg_list_len(m.params));
        out_str(", lox_fn_");
        out_int(fid);
        out_str(", ");
        out_int(nup);
        out_str(");");
        var k: i32 = 0;
        while k < nup {
            let cap = cg_env_uid_at(fid, k);
            out_str("\n");
            out_indent(depth);
            out_str("_lox_cf_");
            out_int(fid);
            out_str("->upvalues[");
            out_int(k);
            out_str("] = ");
            cg_emit_cell_ptr(cap);
            if cgen_had_error { return; }
            out_str(";");
            k += 1;
        }
        out_str("\n");
        out_indent(depth);
        out_str("lox_method(");
        cg_emit_var_read(name, uid);
        out_str(", ");
        cg_emit_cstring_tok(m.name);
        out_str(", ");
        out_int(m.name.len as i32);
        out_str(", OBJ_VAL(_lox_cf_");
        out_int(fid);
        out_str("));");
        mcell = cg_cells[mcell].next;
    }
}

recursive fn cg_emit_stmt(stmt_id: i32, depth: i32) {
    if cgen_had_error { return; }
    match cg_r_stmts[stmt_id] {
        Block b => {
            out_indent(depth);
            cg_emit_block_body(b.stmts, depth);
        },
        Class c => {
            cg_emit_class(c.name, c.uid, c.super_expr, c.super_token, c.super_uid,
                          c.methods, depth);
        },
        Expression e => {
            out_indent(depth);
            out_str("(void)(");
            cg_emit_expr(e.expr);
            if cgen_had_error { return; }
            out_str(");");
        },
        FunDecl f => {
            cg_emit_fun_decl(f.name, f.uid, f.fid, f.params, depth);
        },
        If i => {
            out_indent(depth);
            out_str("if (!lox_is_falsey(");
            cg_emit_expr(i.cond);
            if cgen_had_error { return; }
            out_str(")) ");
            cg_emit_branch(i.then_branch, depth);
            if cgen_had_error { return; }
            if i.else_branch >= 0 {
                out_str(" else ");
                cg_emit_branch(i.else_branch, depth);
            }
        },
        Print p => {
            out_indent(depth);
            out_str("lox_print(");
            cg_emit_expr(p.expr);
            if cgen_had_error { return; }
            out_str(");");
        },
        Return r => {
            out_indent(depth);
            out_str("return ");
            if r.value >= 0 {
                cg_emit_expr(r.value);
                if cgen_had_error { return; }
            } else if cgen_emit_initializer {
                out_str("receiver");
            } else {
                out_str("NIL_VAL");
            }
            out_str(";");
        },
        VarDecl v => {
            let tok = v.name;
            let uid = v.uid;
            let is_global = cg_uid_is_global(uid);
            let boxed = cg_uid_is_boxed(uid);
            let init = v.init;
            out_indent(depth);
            if is_global {
                cg_emit_name(tok, uid);
                out_str(" = ");
                if init >= 0 {
                    cg_emit_expr(init);
                    if cgen_had_error { return; }
                } else {
                    out_str("NIL_VAL");
                }
                out_str(";\n");
                out_indent(depth);
                cg_emit_dname(tok, uid);
                out_str(" = true;");
            } else if boxed {
                out_str("LoxCell* ");
                cg_emit_name(tok, uid);
                out_str(" = lox_newcell(");
                if init >= 0 {
                    cg_emit_expr(init);
                    if cgen_had_error { return; }
                } else {
                    out_str("NIL_VAL");
                }
                out_str(");\n");
                out_indent(depth);
                out_str("(void)");
                cg_emit_name(tok, uid);
                out_str(";");
            } else {
                out_str("Value ");
                cg_emit_name(tok, uid);
                out_str(" = ");
                if init >= 0 {
                    cg_emit_expr(init);
                    if cgen_had_error { return; }
                } else {
                    out_str("NIL_VAL");
                }
                out_str(";\n");
                out_indent(depth);
                out_str("(void)");
                cg_emit_name(tok, uid);
                out_str(";");
            }
        },
        While w => {
            out_indent(depth);
            out_str("for (;;) {\n");
            var cell = cg_lists[w.pre].head;
            while cell >= 0 {
                cg_emit_stmt(cg_cells[cell].val, depth + 1);
                if cgen_had_error { return; }
                out_str("\n");
                cell = cg_cells[cell].next;
            }
            out_indent(depth + 1);
            out_str("if (lox_is_falsey(");
            cg_emit_expr(w.cond);
            if cgen_had_error { return; }
            out_str(")) break;\n");
            out_indent(depth + 1);
            cg_emit_branch(w.body, depth + 1);
            if cgen_had_error { return; }
            out_str("\n");
            out_indent(depth);
            out_str("}");
        },
    }
}

// --- function collection and emission ------------------------------------

recursive fn cg_collect_funs_stmt(stmt_id: i32, out_lid: i32) {
    match cg_r_stmts[stmt_id] {
        Block b => { cg_collect_funs_list(b.stmts, out_lid); },
        Class c => {
            var mcell = cg_lists[c.methods].head;
            while mcell >= 0 {
                let m = cg_r_methods[cg_cells[mcell].val];
                let fd = cg_alloc_fun_desc(FunDesc {
                    name:           m.name,
                    func_id:        m.func_id,
                    this_uid:       m.this_uid,
                    is_initializer: m.is_initializer,
                    params:         m.params,
                    body:           m.body,
                });
                cg_list_push(out_lid, fd);
                cg_collect_funs_list(m.body, out_lid);
                mcell = cg_cells[mcell].next;
            }
        },
        FunDecl f => {
            let fd = cg_alloc_fun_desc(FunDesc {
                name:           f.name,
                func_id:        f.fid,
                this_uid:       0,
                is_initializer: false,
                params:         f.params,
                body:           f.body,
            });
            cg_list_push(out_lid, fd);
            cg_collect_funs_list(f.body, out_lid);
        },
        If i => {
            cg_collect_funs_stmt(i.then_branch, out_lid);
            if i.else_branch >= 0 {
                cg_collect_funs_stmt(i.else_branch, out_lid);
            }
        },
        While w => {
            cg_collect_funs_stmt(w.body, out_lid);
            cg_collect_funs_list(w.pre, out_lid);
        },
        _ => {},
    }
}

recursive fn cg_collect_funs_list(lid: i32, out_lid: i32) {
    var c = cg_lists[lid].head;
    while c >= 0 {
        cg_collect_funs_stmt(cg_cells[c].val, out_lid);
        c = cg_cells[c].next;
    }
}

fn cg_emit_function(fun_id: i32) {
    let f = cg_fun_descs[fun_id];
    let fid = f.func_id;
    let arity = cg_list_len(f.params);

    out_str("static Value lox_fn_");
    out_int(fid);
    out_str("(ObjCFun* self, Value receiver, Value* args, int argCount, int callLine) {\n");
    out_str("  if (argCount != ");
    out_int(arity);
    out_str(") lox_arity(callLine, ");
    out_int(arity);
    out_str(", argCount);\n");
    out_str("  (void)self; (void)receiver; (void)args;\n");

    var idx: i32 = 0;
    var c = cg_lists[f.params].head;
    while c >= 0 {
        let p = cg_params[cg_cells[c].val];
        if cg_uid_is_boxed(p.uid) {
            out_str("  LoxCell* ");
            cg_emit_name(p.tok, p.uid);
            out_str(" = lox_newcell(args[");
            out_int(idx);
            out_str("]);\n");
        } else {
            out_str("  Value ");
            cg_emit_name(p.tok, p.uid);
            out_str(" = args[");
            out_int(idx);
            out_str("];\n");
        }
        out_str("  (void)");
        cg_emit_name(p.tok, p.uid);
        out_str(";\n");
        if cgen_had_error { return; }
        idx += 1;
        c = cg_cells[c].next;
    }
    if f.this_uid != 0 {
        let tok = cg_uid_tok(f.this_uid);
        if cg_uid_is_boxed(f.this_uid) {
            out_str("  LoxCell* ");
            cg_emit_name(tok, f.this_uid);
            out_str(" = lox_newcell(receiver);\n");
        } else {
            out_str("  Value ");
            cg_emit_name(tok, f.this_uid);
            out_str(" = receiver;\n");
        }
        out_str("  (void)");
        cg_emit_name(tok, f.this_uid);
        out_str(";\n");
    }

    cgen_emit_func = fid;
    cgen_emit_initializer = f.is_initializer;
    c = cg_lists[f.body].head;
    while c >= 0 {
        cg_emit_stmt(cg_cells[c].val, 1);
        if cgen_had_error { return; }
        out_str("\n");
        c = cg_cells[c].next;
    }
    cgen_emit_initializer = false;
    cgen_emit_func = 0;
    if f.is_initializer {
        out_str("  return receiver;\n}\n");
    } else {
        out_str("  return NIL_VAL;\n}\n");
    }
}

fn cg_clock_referenced() -> bool {
    var i: i64 = 0;
    while i < cg_use_count {
        if cg_uses[i].uid == cgen_clock_uid { return true; }
        i += 1;
    }
    return false;
}

fn cg_clock_used() -> bool {
    if cgen_clock_declared { return true; }
    return cg_clock_referenced();
}

fn cg_emit_program(flat: i32) -> bool {
    cg_build_envs();
    let funs = cg_new_list();
    cg_collect_funs_list(flat, funs);

    out_str("#include \"loxrt.h\"\n");
    out_str("\n");

    var uid: i32 = 1;
    while uid <= uid_count {
        if cg_uid_is_global(uid) {
            var emit_it = true;
            if uid == cgen_clock_uid && !cg_clock_used() {
                emit_it = false;
            }
            if emit_it {
                let tok = cg_uid_tok(uid);
                out_str("static Value ");
                cg_emit_name(tok, uid);
                out_str(";\nstatic bool ");
                cg_emit_dname(tok, uid);
                out_str(";\n");
            }
        }
        uid += 1;
    }
    out_str("\n");

    var c = cg_lists[funs].head;
    while c >= 0 {
        let f = cg_fun_descs[cg_cells[c].val];
        out_str("static Value lox_fn_");
        out_int(f.func_id);
        out_str("(ObjCFun* self, Value receiver, Value* args, int argCount, int callLine);\n");
        c = cg_cells[c].next;
    }
    out_str("\n");

    c = cg_lists[funs].head;
    while c >= 0 {
        cg_emit_function(cg_cells[c].val);
        if cgen_had_error { return false; }
        out_str("\n");
        c = cg_cells[c].next;
    }

    cgen_emit_func = 0;
    out_str("int main(void) {\n  lox_init();\n");
    if cg_clock_referenced() {
        let tok = cg_uid_tok(cgen_clock_uid);
        out_str("  ");
        cg_emit_name(tok, cgen_clock_uid);
        out_str(" = lox_clock();\n  ");
        cg_emit_dname(tok, cgen_clock_uid);
        out_str(" = true;\n");
    }
    c = cg_lists[flat].head;
    while c >= 0 {
        cg_emit_stmt(cg_cells[c].val, 1);
        if cgen_had_error { return false; }
        out_str("\n");
        c = cg_cells[c].next;
    }
    out_str("  lox_free();\n  return 0;\n}\n");
    return !cgen_had_error;
}
