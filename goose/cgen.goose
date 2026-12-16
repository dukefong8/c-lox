// AST-to-C backend: parse, semantic checks, resolve, lower, embedded C
// runtime, and streaming C emission.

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
    Set { name: Tok, object: i32, value: i32 },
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
    While { cond: i32, body: i32 },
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
}

// Resolved/lowered IR statements.
enum RStmt {
    Block { stmts: i32 },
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

var cg_p_exprs: PExpr[>..] = [];
var cg_p_expr_count: i64 = 0;
var cg_p_stmts: PStmt[>..] = [];
var cg_p_stmt_count: i64 = 0;
var cg_r_exprs: RExpr[>..] = [];
var cg_r_expr_count: i64 = 0;
var cg_r_stmts: RStmt[>..] = [];
var cg_r_stmt_count: i64 = 0;
var cg_p_params: Tok[>..] = [];
var cg_p_param_count: i64 = 0;
var cg_lists: ListDesc[>..] = [];
var cg_list_count: i64 = 0;
var cg_cells: ListCell[>..] = [];
var cg_cell_count: i64 = 0;
var cg_params: ParamDesc[>..] = [];
var cg_param_count: i64 = 0;

// Synthetic token text lives in source_store so every Tok resolves through
// the same source offsets.
var syn_tmp_start: i64 = -1;
var syn_bang_start: i64 = -1;
var syn_clock_start: i64 = -1;

fn init_cgen_synth() {
    if syn_tmp_start >= 0 { return; }
    syn_tmp_start = source_store.len;
    source_store.append("$t");
    syn_bang_start = source_store.len;
    source_store.append("!");
    syn_clock_start = source_store.len;
    source_store.append("clock");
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
const UID_BOXED: u8 = 2;

var uid_info_tbl: UidInfo[>..] = [];
var uid_toks: Tok[>..] = [];
var uid_count: i32 = 0;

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
    len: i64 = 0,
    uid: i32 = -1,
    next: i32 = -1,
}

struct Scope {
    head: i32 = -1,
    tail: i32 = -1,
    parent: i32 = -1,
    fid: i32 = 0,
    script_direct: bool = false,
}

var cg_bindings: Binding[>..] = [];
var cg_binding_count: i64 = 0;
var cg_scopes: Scope[>..] = [];
var cg_scope_count: i64 = 0;

fn cg_reset_scopes() {
    cg_binding_count = 0;
    cg_scope_count = 0;
}

fn cg_new_scope(parent: i32, fid: i32) -> i32 {
    let id = cg_scope_count as i32;
    let s = Scope { head: -1, tail: -1, parent: parent, fid: fid, script_direct: false };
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
var cg_uses: Use[>..] = [];
var cg_use_count: i64 = 0;
var cg_func_parent: i32[>..] = [];
var cg_func_parent_count: i64 = 0;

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

var cgen_had_error: bool = false;
var cgen_func_count: i32 = 0;
var cgen_clock_uid: i32 = 0;
var cgen_out: u8[>..] = [];
var cgen_emit_func: i32 = 0;
const CGEN_SINK_LIMIT: i64 = 49152;
var cgen_sink_path: u8[>..] = [];
var cgen_sink_active: bool = false;
var cgen_sink_failed: bool = false;

fn cg_reset_all() {
    cgen_had_error = false;
    cgen_func_count = 0;
    cgen_clock_uid = 0;
    cgen_emit_func = 0;
    cgen_out.clear();
    cgen_sink_path.clear();
    cgen_sink_active = false;
    cgen_sink_failed = false;
    source_store.clear();
    syn_tmp_start = -1;
    syn_bang_start = -1;
    syn_clock_start = -1;
    cg_p_exprs.clear();
    cg_p_stmts.clear();
    cg_r_exprs.clear();
    cg_r_stmts.clear();
    cg_p_params.clear();
    cg_lists.clear();
    cg_cells.clear();
    cg_params.clear();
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

var p_prev: Token = Token { .. };
var p_cur: Token = Token { .. };
var p_had_error: bool = false;
var p_panic: bool = false;
var p_thrown: bool = false;
var p_decl_depth: i32 = 0;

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
    return cg_alloc_pstmt(PStmt.While { cond: condition, body: body });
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
    p_consume(TK_SEMICOLON, "Expect ';' after loop condition.");
    if p_thrown { return -1; }

    var increment: i32 = -1;
    if !p_check(TK_RIGHT_PAREN) {
        increment = p_expression();
        if p_thrown { return -1; }
    }
    p_consume(TK_RIGHT_PAREN, "Expect ')' after for clauses.");
    if p_thrown { return -1; }

    var body = p_statement();
    if p_thrown { return -1; }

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
    body = cg_alloc_pstmt(PStmt.While { cond: condition, body: body });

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
                    return cg_alloc_pexpr(PExpr.Set { name: g.name, object: g.object, value: value });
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

recursive fn cg_check_expr(eid: i32) {
    if cgen_had_error { return; }
    match cg_p_exprs[eid] {
        Literal _ => {},
        Assign a => { cg_check_expr(a.value); },
        Binary b => {
            cg_check_expr(b.left);
            cg_check_expr(b.right);
        },
        Call c => {
            cg_check_expr(c.callee);
            var cell = cg_lists[c.args].head;
            while cell >= 0 {
                cg_check_expr(cg_cells[cell].val);
                if cgen_had_error { return; }
                cell = cg_cells[cell].next;
            }
        },
        Get g => { cgen_error(g.name.line, "unsupported 'properties'"); },
        Grouping g => { cg_check_expr(g.expr); },
        Logical l => {
            cg_check_expr(l.left);
            cg_check_expr(l.right);
        },
        Set s => { cgen_error(s.name.line, "unsupported 'setters'"); },
        Super s => { cgen_error(s.keyword.line, "unsupported 'super'"); },
        This t => { cgen_error(t.keyword.line, "unsupported 'this'"); },
        Unary u => { cg_check_expr(u.operand); },
        Variable _ => {},
    }
}

recursive fn cg_check_stmt(sid: i32, in_fun: bool) {
    if cgen_had_error { return; }
    match cg_p_stmts[sid] {
        Block b => {
            var cell = cg_lists[b.stmts].head;
            while cell >= 0 {
                cg_check_stmt(cg_cells[cell].val, in_fun);
                if cgen_had_error { return; }
                cell = cg_cells[cell].next;
            }
        },
        Class c => { cgen_error(c.name.line, "unsupported 'classes'"); },
        Expression e => { cg_check_expr(e.expr); },
        Function f => {
            var cell = cg_lists[f.body].head;
            while cell >= 0 {
                cg_check_stmt(cg_cells[cell].val, true);
                if cgen_had_error { return; }
                cell = cg_cells[cell].next;
            }
        },
        If i => {
            cg_check_expr(i.cond);
            if cgen_had_error { return; }
            cg_check_stmt(i.then_branch, in_fun);
            if cgen_had_error { return; }
            if i.else_branch >= 0 {
                cg_check_stmt(i.else_branch, in_fun);
            }
        },
        Print p => { cg_check_expr(p.expr); },
        Return r => {
            if !in_fun {
                cgen_error_at(r.keyword, "Can't return from top-level code.");
                return;
            }
            if r.value >= 0 {
                cg_check_expr(r.value);
            }
        },
        Var v => {
            if v.init >= 0 {
                cg_check_expr(v.init);
            }
        },
        While w => {
            cg_check_expr(w.cond);
            if cgen_had_error { return; }
            cg_check_stmt(w.body, in_fun);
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
    let uid = cg_new_uid(cg_scopes[sid].fid, tok, false);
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
        var found_uid: i32 = -1;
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

fn cg_record_use(uid: i32, decl_func: i32, user_func: i32) {
    cg_push_use(uid, user_func);
    if uid > 0 && decl_func != user_func && !cg_uid_is_global(uid) {
        cg_uid_set_boxed(uid);
    }
}

recursive fn cg_resolve_expr(sid: i32, eid: i32) -> i32 {
    if cgen_had_error { return NO_ID; }
    match cg_p_exprs[eid] {
        Literal l => {
            return cg_alloc_rexpr(RExpr.Literal { lit: l.lit });
        },
        Assign a => {
            let found, uid, decl_func = cg_scope_lookup(sid, a.name);
            let value = cg_resolve_expr(sid, a.value);
            if cgen_had_error { return NO_ID; }
            if found && uid >= 0 {
                cg_record_use(uid, decl_func, cg_scopes[sid].fid);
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
            let callee = cg_resolve_expr(sid, c.callee);
            if cgen_had_error { return NO_ID; }
            let rargs = cg_new_list();
            var cell = cg_lists[c.args].head;
            while cell >= 0 {
                let a = cg_resolve_expr(sid, cg_cells[cell].val);
                if cgen_had_error { return NO_ID; }
                cg_list_push(rargs, a);
                cell = cg_cells[cell].next;
            }
            return cg_alloc_rexpr(RExpr.Call { paren: c.paren, callee: callee, args: rargs });
        },
        Get g => {
            cgen_error(g.name.line, "internal: unlowered get");
            return NO_ID;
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
            cgen_error(s.name.line, "internal: unlowered set");
            return NO_ID;
        },
        Super s => {
            cgen_error(s.keyword.line, "internal: unlowered super");
            return NO_ID;
        },
        This t => {
            cgen_error(t.keyword.line, "internal: unlowered this");
            return NO_ID;
        },
        Unary u => {
            let x = cg_resolve_expr(sid, u.operand);
            if cgen_had_error { return NO_ID; }
            return cg_alloc_rexpr(RExpr.Unary { op: u.op, operand: x });
        },
        Variable v => {
            let found, uid, decl_func = cg_scope_lookup(sid, v.name);
            if found && uid >= 0 {
                cg_record_use(uid, decl_func, cg_scopes[sid].fid);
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
    }
}

recursive fn cg_resolve_stmt(sid: i32, stmt_id: i32) -> i32 {
    if cgen_had_error { return NO_ID; }
    match cg_p_stmts[stmt_id] {
        Block b => {
            let child = cg_new_scope(sid, cg_scopes[sid].fid);
            let body = cg_new_list();
            cg_resolve_list(child, b.stmts, body);
            if cgen_had_error { return NO_ID; }
            return cg_alloc_rstmt(RStmt.Block { stmts: body });
        },
        Class c => {
            cgen_error(c.name.line, "internal: unlowered class");
            return NO_ID;
        },
        Expression e => {
            let x = cg_resolve_expr(sid, e.expr);
            if cgen_had_error { return NO_ID; }
            return cg_alloc_rstmt(RStmt.Expression { expr: x });
        },
        Function f => {
            let uid = cg_scope_reuse_or_bind(sid, f.name);
            if cgen_had_error { return NO_ID; }
            cgen_func_count += 1;
            let fid = cgen_func_count;
            cg_push_func_parent(cg_scopes[sid].fid);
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
            return cg_alloc_rstmt(RStmt.FunDecl {
                name: f.name,
                params: rparams,
                body: rbody,
                uid: uid,
                fid: fid,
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
                cond: cond,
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
    var c = cg_lists[root].head;
    while c >= 0 {
        cg_check_stmt(cg_cells[c].val, false);
        if cgen_had_error { return; }
        c = cg_cells[c].next;
    }
}

fn cg_resolve_program(root: i32) -> i32 {
    // Predefine clock as a script global.
    let clock_tok = Tok {
        kind: TK_IDENTIFIER,
        start: syn_clock_start,
        len: 5,
        line: 1,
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
            Function f => { cg_scope_bind(top, f.name); },
            Var v => { cg_scope_bind(top, v.name); },
            _ => {},
        }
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
            if !l_spilled && (cg_list_len(rpre) > 0 || cg_expr_has_effect(r)) {
                // Right has side effects or pre-statements: capture the
                // left value before those statements run.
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
                cond: test,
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
                    if cg_list_len(cg_cells[lpc].val) > 0 || cg_expr_has_effect(cg_cells[lc].val) {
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
                name: f.name,
                params: f.params,
                body: rbody,
                uid: f.uid,
                fid: f.fid,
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
                cond: cond,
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
                pre: cpre,
            }));
        },
    }
}

fn cg_lower_program(resolved: i32) -> i32 {
    let flat = cg_new_list();
    cg_lower_body(resolved, flat);
    return flat;
}

// Embedded C runtime for C code emitted by --emit-c. Matches the
// original loxrt/value/object behavior without external headers.
//
// This is the accepted standalone fork of loxrt.h/loxrt.c: generated C must
// compile with just a C compiler and libc, while loxrt.h/loxrt.c remains the
// runtime for the legacy C cgen. Keep both behaviorally aligned.

fn cg_emit_runtime() {
    out_str("#include <stdbool.h>\n");
    out_str("#include <stdint.h>\n");
    out_str("#include <stdio.h>\n");
    out_str("#include <stdlib.h>\n");
    out_str("#include <string.h>\n");
    out_str("#include <time.h>\n");
    out_str("\n");
    out_str("typedef struct Obj Obj;\n");
    out_str("typedef struct ObjString ObjString;\n");
    out_str("typedef struct ObjCFun ObjCFun;\n");
    out_str("\n");
    out_str("typedef enum { VAL_BOOL, VAL_NIL, VAL_NUMBER, VAL_OBJ } ValueType;\n");
    out_str("typedef struct Value {\n");
    out_str("  ValueType type;\n");
    out_str("  union { bool boolean; double number; Obj* obj; } as;\n");
    out_str("} Value;\n");
    out_str("\n");
    out_str("#define IS_BOOL(v)   ((v).type == VAL_BOOL)\n");
    out_str("#define IS_NIL(v)    ((v).type == VAL_NIL)\n");
    out_str("#define IS_NUMBER(v) ((v).type == VAL_NUMBER)\n");
    out_str("#define IS_OBJ(v)    ((v).type == VAL_OBJ)\n");
    out_str("#define AS_BOOL(v)   ((v).as.boolean)\n");
    out_str("#define AS_NUMBER(v) ((v).as.number)\n");
    out_str("#define AS_OBJ(v)    ((v).as.obj)\n");
    out_str("#define BOOL_VAL(v)   ((Value){VAL_BOOL, {.boolean = (v)}})\n");
    out_str("#define NIL_VAL       ((Value){VAL_NIL, {.number = 0}})\n");
    out_str("#define NUMBER_VAL(v) ((Value){VAL_NUMBER, {.number = (v)}})\n");
    out_str("#define OBJ_VAL(o)    ((Value){VAL_OBJ, {.obj = (Obj*)(o)}})\n");
    out_str("\n");
    out_str("typedef enum { OBJ_STRING, OBJ_CFUN, OBJ_NATIVE } ObjType;\n");
    out_str("\n");
    out_str("struct Obj {\n");
    out_str("  ObjType type;\n");
    out_str("  Obj* next;\n");
    out_str("};\n");
    out_str("\n");
    out_str("struct ObjString {\n");
    out_str("  Obj obj;\n");
    out_str("  int length;\n");
    out_str("  char* chars;\n");
    out_str("  uint32_t hash;\n");
    out_str("};\n");
    out_str("\n");
    out_str("typedef Value (*NativeFn)(int argCount, Value* args);\n");
    out_str("typedef struct ObjNative {\n");
    out_str("  Obj obj;\n");
    out_str("  NativeFn function;\n");
    out_str("} ObjNative;\n");
    out_str("\n");
    out_str("typedef Value (*LoxCFunFn)(ObjCFun* self, Value* args, int argCount, int callLine);\n");
    out_str("struct ObjCFun {\n");
    out_str("  Obj obj;\n");
    out_str("  ObjString* name;\n");
    out_str("  int arity;\n");
    out_str("  LoxCFunFn function;\n");
    out_str("  int upvalueCount;\n");
    out_str("  Value** upvalues;\n");
    out_str("};\n");
    out_str("\n");
    out_str("typedef struct LoxCell {\n");
    out_str("  Value value;\n");
    out_str("  struct LoxCell* next;\n");
    out_str("} LoxCell;\n");
    out_str("\n");
    out_str("static Obj* lox_objects = NULL;\n");
    out_str("static ObjString** lox_stable = NULL;\n");
    out_str("static int lox_stable_cap = 0;\n");
    out_str("static int lox_stable_count = 0;\n");
    out_str("static LoxCell* lox_cells = NULL;\n");
    out_str("\n");
    out_str("static inline void* lox_alloc(size_t n) {\n");
    out_str("  void* p = calloc(1, n);\n");
    out_str("  if (p == NULL) exit(1);\n");
    out_str("  return p;\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline uint32_t lox_hash(const char* key, int length) {\n");
    out_str("  uint32_t hash = 2166136261u;\n");
    out_str("  for (int i = 0; i < length; i++) {\n");
    out_str("    hash ^= (uint8_t)key[i];\n");
    out_str("    hash *= 16777619u;\n");
    out_str("  }\n");
    out_str("  return hash;\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline ObjString* lox_find_string(const char* chars, int length, uint32_t hash) {\n");
    out_str("  if (lox_stable_cap == 0) return NULL;\n");
    out_str("  int mask = lox_stable_cap - 1;\n");
    out_str("  int idx = (int)(hash & (uint32_t)mask);\n");
    out_str("  for (;;) {\n");
    out_str("    ObjString* s = lox_stable[idx];\n");
    out_str("    if (s == NULL) return NULL;\n");
    out_str("    if (s->length == length && s->hash == hash &&\n");
    out_str("        memcmp(s->chars, chars, (size_t)length) == 0) {\n");
    out_str("      return s;\n");
    out_str("    }\n");
    out_str("    idx = (idx + 1) & mask;\n");
    out_str("  }\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline void lox_grow_stable(void) {\n");
    out_str("  int new_cap = lox_stable_cap < 16 ? 16 : lox_stable_cap * 2;\n");
    out_str("  ObjString** next = (ObjString**)lox_alloc(sizeof(ObjString*) * (size_t)new_cap);\n");
    out_str("  int mask = new_cap - 1;\n");
    out_str("  for (int i = 0; i < lox_stable_cap; i++) {\n");
    out_str("    ObjString* s = lox_stable[i];\n");
    out_str("    if (s == NULL) continue;\n");
    out_str("    int idx = (int)(s->hash & (uint32_t)mask);\n");
    out_str("    while (next[idx] != NULL) idx = (idx + 1) & mask;\n");
    out_str("    next[idx] = s;\n");
    out_str("  }\n");
    out_str("  free(lox_stable);\n");
    out_str("  lox_stable = next;\n");
    out_str("  lox_stable_cap = new_cap;\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline void lox_add_stable(ObjString* string) {\n");
    out_str("  if (lox_stable_cap == 0 || (lox_stable_count + 1) * 4 >= lox_stable_cap * 3) {\n");
    out_str("    lox_grow_stable();\n");
    out_str("  }\n");
    out_str("  int mask = lox_stable_cap - 1;\n");
    out_str("  int idx = (int)(string->hash & (uint32_t)mask);\n");
    out_str("  while (lox_stable[idx] != NULL) idx = (idx + 1) & mask;\n");
    out_str("  lox_stable[idx] = string;\n");
    out_str("  lox_stable_count++;\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline void lox_track(Obj* obj) {\n");
    out_str("  obj->next = lox_objects;\n");
    out_str("  lox_objects = obj;\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline ObjString* lox_allocate_string(char* chars, int length, uint32_t hash) {\n");
    out_str("  ObjString* string = (ObjString*)lox_alloc(sizeof(ObjString));\n");
    out_str("  string->obj.type = OBJ_STRING;\n");
    out_str("  string->length = length;\n");
    out_str("  string->chars = chars;\n");
    out_str("  string->hash = hash;\n");
    out_str("  lox_track((Obj*)string);\n");
    out_str("  lox_add_stable(string);\n");
    out_str("  return string;\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline ObjString* lox_copy_string(const char* chars, int length) {\n");
    out_str("  uint32_t hash = lox_hash(chars, length);\n");
    out_str("  ObjString* interned = lox_find_string(chars, length, hash);\n");
    out_str("  if (interned != NULL) return interned;\n");
    out_str("  char* heap_chars = (char*)lox_alloc((size_t)length + 1);\n");
    out_str("  memcpy(heap_chars, chars, (size_t)length);\n");
    out_str("  heap_chars[length] = '\\0';\n");
    out_str("  return lox_allocate_string(heap_chars, length, hash);\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline ObjString* lox_take_string(char* chars, int length) {\n");
    out_str("  uint32_t hash = lox_hash(chars, length);\n");
    out_str("  ObjString* interned = lox_find_string(chars, length, hash);\n");
    out_str("  if (interned != NULL) {\n");
    out_str("    free(chars);\n");
    out_str("    return interned;\n");
    out_str("  }\n");
    out_str("  return lox_allocate_string(chars, length, hash);\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline ObjCFun* newCFun(const char* name, int length, int arity,\n");
    out_str("                        LoxCFunFn function, int upvalueCount) {\n");
    out_str("  ObjCFun* f = (ObjCFun*)lox_alloc(sizeof(ObjCFun));\n");
    out_str("  f->obj.type = OBJ_CFUN;\n");
    out_str("  lox_track((Obj*)f);\n");
    out_str("  f->arity = arity;\n");
    out_str("  f->function = function;\n");
    out_str("  f->upvalueCount = upvalueCount;\n");
    out_str("  f->name = lox_copy_string(name, length);\n");
    out_str("  int n = upvalueCount > 0 ? upvalueCount : 1;\n");
    out_str("  f->upvalues = (Value**)lox_alloc(sizeof(Value*) * (size_t)n);\n");
    out_str("  for (int i = 0; i < upvalueCount; i++) f->upvalues[i] = NULL;\n");
    out_str("  return f;\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline Value lox_string(const char* chars, int length) {\n");
    out_str("  return OBJ_VAL(lox_copy_string(chars, length));\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline bool lox_is_falsey(Value value) {\n");
    out_str("  return IS_NIL(value) || (IS_BOOL(value) && !AS_BOOL(value));\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline void lox_error(int line, const char* message) {\n");
    out_str("  fprintf(stderr, \"%s\\n[line %d] in script\\n\", message, line);\n");
    out_str("  exit(70);\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline bool lox_values_equal(Value a, Value b) {\n");
    out_str("  if (a.type != b.type) return false;\n");
    out_str("  switch (a.type) {\n");
    out_str("    case VAL_BOOL: return AS_BOOL(a) == AS_BOOL(b);\n");
    out_str("    case VAL_NIL: return true;\n");
    out_str("    case VAL_NUMBER: return AS_NUMBER(a) == AS_NUMBER(b);\n");
    out_str("    case VAL_OBJ: return AS_OBJ(a) == AS_OBJ(b);\n");
    out_str("    default: return false;\n");
    out_str("  }\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline void lox_print_value(Value value) {\n");
    out_str("  switch (value.type) {\n");
    out_str("    case VAL_NIL: printf(\"nil\"); break;\n");
    out_str("    case VAL_BOOL: printf(AS_BOOL(value) ? \"true\" : \"false\"); break;\n");
    out_str("    case VAL_NUMBER: printf(\"%g\", AS_NUMBER(value)); break;\n");
    out_str("    case VAL_OBJ: {\n");
    out_str("      Obj* obj = AS_OBJ(value);\n");
    out_str("      if (obj->type == OBJ_STRING) {\n");
    out_str("        printf(\"%s\", ((ObjString*)obj)->chars);\n");
    out_str("      } else if (obj->type == OBJ_CFUN) {\n");
    out_str("        printf(\"<fn %s>\", ((ObjCFun*)obj)->name->chars);\n");
    out_str("      } else if (obj->type == OBJ_NATIVE) {\n");
    out_str("        printf(\"<native fn>\");\n");
    out_str("      }\n");
    out_str("      break;\n");
    out_str("    }\n");
    out_str("  }\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline void lox_print(Value value) {\n");
    out_str("  lox_print_value(value);\n");
    out_str("  printf(\"\\n\");\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline void lox_require_numbers(Value a, Value b, int line) {\n");
    out_str("  if (!IS_NUMBER(a) || !IS_NUMBER(b)) lox_error(line, \"Operands must be numbers.\");\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline Value lox_add(Value a, Value b, int line) {\n");
    out_str("  if (IS_OBJ(a) && IS_OBJ(b) && AS_OBJ(a)->type == OBJ_STRING && AS_OBJ(b)->type == OBJ_STRING) {\n");
    out_str("    ObjString* as = (ObjString*)AS_OBJ(a);\n");
    out_str("    ObjString* bs = (ObjString*)AS_OBJ(b);\n");
    out_str("    int length = as->length + bs->length;\n");
    out_str("    char* chars = (char*)lox_alloc((size_t)length + 1);\n");
    out_str("    memcpy(chars, as->chars, (size_t)as->length);\n");
    out_str("    memcpy(chars + as->length, bs->chars, (size_t)bs->length);\n");
    out_str("    chars[length] = '\\0';\n");
    out_str("    return OBJ_VAL(lox_take_string(chars, length));\n");
    out_str("  }\n");
    out_str("  if (IS_NUMBER(a) && IS_NUMBER(b)) return NUMBER_VAL(AS_NUMBER(a) + AS_NUMBER(b));\n");
    out_str("  lox_error(line, \"Operands must be two numbers or two strings.\");\n");
    out_str("  return NIL_VAL;\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline Value lox_sub(Value a, Value b, int line) {\n");
    out_str("  lox_require_numbers(a, b, line);\n");
    out_str("  return NUMBER_VAL(AS_NUMBER(a) - AS_NUMBER(b));\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline Value lox_mul(Value a, Value b, int line) {\n");
    out_str("  lox_require_numbers(a, b, line);\n");
    out_str("  return NUMBER_VAL(AS_NUMBER(a) * AS_NUMBER(b));\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline Value lox_div(Value a, Value b, int line) {\n");
    out_str("  lox_require_numbers(a, b, line);\n");
    out_str("  return NUMBER_VAL(AS_NUMBER(a) / AS_NUMBER(b));\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline Value lox_negate(Value value, int line) {\n");
    out_str("  if (!IS_NUMBER(value)) lox_error(line, \"Operand must be a number.\");\n");
    out_str("  return NUMBER_VAL(-AS_NUMBER(value));\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline Value lox_not(Value value) {\n");
    out_str("  return BOOL_VAL(lox_is_falsey(value));\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline Value lox_equal(Value a, Value b) {\n");
    out_str("  return BOOL_VAL(lox_values_equal(a, b));\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline Value lox_greater(Value a, Value b, int line) {\n");
    out_str("  lox_require_numbers(a, b, line);\n");
    out_str("  return BOOL_VAL(AS_NUMBER(a) > AS_NUMBER(b));\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline Value lox_less(Value a, Value b, int line) {\n");
    out_str("  lox_require_numbers(a, b, line);\n");
    out_str("  return BOOL_VAL(AS_NUMBER(a) < AS_NUMBER(b));\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline Value lox_undefined(const char* name, int line) {\n");
    out_str("  fprintf(stderr, \"Undefined variable '%s'.\\n[line %d] in script\\n\", name, line);\n");
    out_str("  exit(70);\n");
    out_str("  return NIL_VAL;\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline LoxCell* lox_newcell(Value value) {\n");
    out_str("  LoxCell* cell = (LoxCell*)malloc(sizeof(LoxCell));\n");
    out_str("  if (cell == NULL) exit(1);\n");
    out_str("  cell->value = value;\n");
    out_str("  cell->next = lox_cells;\n");
    out_str("  lox_cells = cell;\n");
    out_str("  return cell;\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline void lox_arity(int line, int want, int got) {\n");
    out_str("  char message[64];\n");
    out_str("  snprintf(message, sizeof(message), \"Expected %d arguments but got %d.\", want, got);\n");
    out_str("  lox_error(line, message);\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline Value lox_clock_native(int argCount, Value* args) {\n");
    out_str("  (void)argCount;\n");
    out_str("  (void)args;\n");
    out_str("  return NUMBER_VAL((double)clock() / CLOCKS_PER_SEC);\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline Value lox_clock(void) {\n");
    out_str("  static Value cached;\n");
    out_str("  static bool initialized = false;\n");
    out_str("  if (!initialized) {\n");
    out_str("    ObjNative* native = (ObjNative*)lox_alloc(sizeof(ObjNative));\n");
    out_str("    native->obj.type = OBJ_NATIVE;\n");
    out_str("    lox_track((Obj*)native);\n");
    out_str("    native->function = lox_clock_native;\n");
    out_str("    cached = OBJ_VAL(native);\n");
    out_str("    initialized = true;\n");
    out_str("  }\n");
    out_str("  return cached;\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline Value lox_call(Value callee, Value* args, int argCount, int line) {\n");
    out_str("  if (IS_OBJ(callee) && AS_OBJ(callee)->type == OBJ_CFUN) {\n");
    out_str("    ObjCFun* function = (ObjCFun*)AS_OBJ(callee);\n");
    out_str("    if (argCount != function->arity) {\n");
    out_str("      lox_arity(line, function->arity, argCount);\n");
    out_str("    }\n");
    out_str("    return function->function(function, args, argCount, line);\n");
    out_str("  }\n");
    out_str("  if (IS_OBJ(callee) && AS_OBJ(callee)->type == OBJ_NATIVE) {\n");
    out_str("    return ((ObjNative*)AS_OBJ(callee))->function(argCount, args);\n");
    out_str("  }\n");
    out_str("  lox_error(line, \"Can only call functions and classes.\");\n");
    out_str("  return NIL_VAL;\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline Value lox_setglobal(Value* slot, bool* defined, const char* name, int line,\n");
    out_str("                           Value rhs) {\n");
    out_str("  if (!*defined) lox_undefined(name, line);\n");
    out_str("  *slot = rhs;\n");
    out_str("  return rhs;\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline void lox_init(void) {\n");
    out_str("}\n");
    out_str("\n");
    out_str("static inline void lox_free(void) {\n");
    out_str("  Obj* o = lox_objects;\n");
    out_str("  while (o != NULL) {\n");
    out_str("    Obj* next = o->next;\n");
    out_str("    if (o->type == OBJ_STRING) {\n");
    out_str("      free(((ObjString*)o)->chars);\n");
    out_str("    } else if (o->type == OBJ_CFUN) {\n");
    out_str("      free(((ObjCFun*)o)->upvalues);\n");
    out_str("    }\n");
    out_str("    free(o);\n");
    out_str("    o = next;\n");
    out_str("  }\n");
    out_str("  LoxCell* cell = lox_cells;\n");
    out_str("  while (cell != NULL) {\n");
    out_str("    LoxCell* next = cell->next;\n");
    out_str("    free(cell);\n");
    out_str("    cell = next;\n");
    out_str("  }\n");
    out_str("  free(lox_stable);\n");
    out_str("  lox_objects = NULL;\n");
    out_str("  lox_stable = NULL;\n");
    out_str("  lox_stable_cap = 0;\n");
    out_str("  lox_stable_count = 0;\n");
    out_str("  lox_cells = NULL;\n");
    out_str("}\n");
}

// emit-c pass: streams C text into cgen_out from the lowered IR.

var cg_env_lists: i32[>..] = [];
var cg_env_count: i32 = 0;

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
            // Ensure the literal is decimal floating-point, not a C octal int.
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
        out_str(");");
    }
}

recursive fn cg_emit_stmt(stmt_id: i32, depth: i32) {
    if cgen_had_error { return; }
    match cg_r_stmts[stmt_id] {
        Block b => {
            out_indent(depth);
            out_str("{\n");
            var cell = cg_lists[b.stmts].head;
            while cell >= 0 {
                cg_emit_stmt(cg_cells[cell].val, depth + 1);
                if cgen_had_error { return; }
                out_str("\n");
                cell = cg_cells[cell].next;
            }
            out_indent(depth);
            out_str("}");
        },
        Expression e => {
            out_indent(depth);
            cg_emit_expr(e.expr);
            if cgen_had_error { return; }
            out_str(";");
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
                out_str(");");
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
        FunDecl f => {
            cg_list_push(out_lid, stmt_id);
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

fn cg_emit_function(stmt_id: i32) {
    match cg_r_stmts[stmt_id] {
        FunDecl f => {
            let uid = f.uid;
            let fid = f.fid;
            let params_lid = f.params;
            let body_lid = f.body;
            let arity = cg_list_len(params_lid);

            out_str("static Value lox_fn_");
            out_int(fid);
            out_str("(ObjCFun* self, Value* args, int argCount, int callLine) {\n");
            out_str("  (void)self;\n  (void)args;\n");
            out_str("  if (argCount != ");
            out_int(arity);
            out_str(") lox_arity(callLine, ");
            out_int(arity);
            out_str(", argCount);\n");

            var idx: i32 = 0;
            var c = cg_lists[params_lid].head;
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
                idx += 1;
                c = cg_cells[c].next;
            }
            cgen_emit_func = fid;
            c = cg_lists[body_lid].head;
            while c >= 0 {
                cg_emit_stmt(cg_cells[c].val, 1);
                if cgen_had_error { return; }
                out_str("\n");
                c = cg_cells[c].next;
            }
            cgen_emit_func = 0;
            out_str("  return NIL_VAL;\n}\n");
        },
        _ => {},
    }
}

fn cg_clock_used() -> bool {
    var i: i64 = 0;
    while i < cg_use_count {
        if cg_uses[i].uid == cgen_clock_uid { return true; }
        i += 1;
    }
    return false;
}

fn cg_emit_program(flat: i32) -> bool {
    cg_build_envs();
    let funs = cg_new_list();
    cg_collect_funs_list(flat, funs);

    cg_emit_runtime();
    out_str("\n");

    // Script globals (script-direct uids with declarations).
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
        match cg_r_stmts[cg_cells[c].val] {
            FunDecl f => {
                out_str("static Value lox_fn_");
                out_int(f.fid);
                out_str("(ObjCFun* self, Value* args, int argCount, int callLine);\n");
            },
            _ => {},
        }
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
    if cg_clock_used() {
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
