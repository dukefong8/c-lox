// Bytecode compiler: a close port of clox's compiler.c, using the shared
// arenas in state.goose.

import std;
import os;
import .state;
import .syntax;
import .gc;
import .scanner;

struct Local {
    name_id: i32 = -1,
    depth: i32 = 0,
    captured: bool = false,
}

struct ClassCompiler {
    enclosing: i32 = -1,
    has_superclass: bool = false,
}

struct UpvalDesc {
    index: u8 = 0,
    is_local: bool = false,
}

struct Compiler {
    enclosing: i32 = -1,
    function: i32 = 0,
    ftype: i32 = 0,
    local_count: i32 = 0,
    scope_depth: i32 = 0,
    locals: Local[256] = [Local { .. }; 256],
    upvalues: UpvalDesc[256] = [UpvalDesc { .. }; 256],
}

var parser_prev: Token = Token { .. };
var parser_cur: Token = Token { .. };
var parser_panic: bool = false;
var parser_had_error: bool = false;

var compilers: Compiler[>..] = [];
var compiler_depth: i32 = 0;
var current_compiler: i32 = -1;
var class_compilers: ClassCompiler[>..] = [];
var class_depth: i32 = 0;
var current_class: i32 = -1;

fn current_function() -> i32 {
    return compilers[current_compiler].function;
}

// --- diagnostics ---------------------------------------------------------

fn error_at(token: Token, message: const u8[:]) {
    if parser_panic { return; }
    parser_panic = true;
    report_token_error(token, message);
    parser_had_error = true;
}

fn error(message: const u8[:]) {
    error_at(parser_prev, message);
}

fn error_at_current(message: const u8[:]) {
    error_at(parser_cur, message);
}

fn advance() {
    parser_prev = parser_cur;
    loop {
        parser_cur = scan_token();
        if parser_cur.kind != TK_ERROR { break; }
        error_at_current(scan_error_message(parser_cur.err));
    }
}

fn consume(kind: i32, message: const u8[:]) {
    if parser_cur.kind == kind {
        advance();
        return;
    }
    error_at_current(message);
}

fn check_kind(kind: i32) -> bool {
    return parser_cur.kind == kind;
}

fn match_tok(kind: i32) -> bool {
    if !check_kind(kind) { return false; }
    advance();
    return true;
}

// --- emitting ------------------------------------------------------------

fn emit_byte(b: u8) {
    write_chunk_byte(current_function(), b, parser_prev.line);
}

fn emit_bytes(b1: u8, b2: u8) {
    emit_byte(b1);
    emit_byte(b2);
}

fn emit_loop(loop_start: i32) {
    emit_byte(OP_LOOP);
    let offset = funs[current_function()].code_len - loop_start + 2;
    if offset > 65535 { error("Loop body too large."); }
    emit_byte(((offset >> 8) & 0xff) as u8);
    emit_byte((offset & 0xff) as u8);
}

fn emit_jump(instruction: u8) -> i32 {
    emit_byte(instruction);
    emit_byte(0xff);
    emit_byte(0xff);
    return funs[current_function()].code_len - 2;
}

fn emit_return() {
    if compilers[current_compiler].ftype == TYPE_INITIALIZER {
        emit_bytes(OP_GET_LOCAL, 0);
    } else {
        emit_byte(OP_NIL);
    }
    emit_byte(OP_RETURN);
}

fn make_constant(value: Value) -> u8 {
    let fid = current_function();
    let count = funs[fid].constant_count;
    if count >= 256 {
        error("Too many constants in one chunk.");
        return 0;
    }
    set_func_const(fid, count, value);
    funs[fid].constant_count = count + 1;
    return count as u8;
}

fn emit_constant(value: Value) {
    emit_bytes(OP_CONSTANT, make_constant(value));
}

fn patch_jump(offset: i32) {
    let fid = current_function();
    let jump = funs[fid].code_len - offset - 2;
    if jump > 65535 { error("Too much code to jump over."); }
    code_set(fid, offset, ((jump >> 8) & 0xff) as u8);
    code_set(fid, offset + 1, (jump & 0xff) as u8);
}

// --- compiler stack ------------------------------------------------------

fn new_function(name_id: i32) -> i32 {
    let id = funs.len as i32;
    funs.push(Func { name: name_id });
    return id;
}

fn begin_compiler(ftype: i32) -> i32 {
    let idx = compiler_depth;
    if idx >= compilers.len {
        compilers.push(Compiler { .. });
    }
    compiler_depth += 1;
    compilers[idx].enclosing = current_compiler;
    compilers[idx].ftype = ftype;
    compilers[idx].local_count = 0;
    compilers[idx].scope_depth = 0;
    let fid = new_function(-1);
    compilers[idx].function = fid;
    current_compiler = idx;
    if ftype != TYPE_SCRIPT {
        funs[fid].name = copy_string(token_text(parser_prev));
    }
    compilers[idx].locals[0].name_id = -1;
    if ftype != TYPE_FUNCTION {
        compilers[idx].locals[0].name_id = copy_string("this");
    }
    compilers[idx].locals[0].depth = 0;
    compilers[idx].locals[0].captured = false;
    compilers[idx].local_count = 1;
    return idx;
}

fn end_compiler() -> i32 {
    emit_return();
    let idx = current_compiler;
    let fid = compilers[idx].function;
    current_compiler = compilers[idx].enclosing;
    compiler_depth -= 1;
    return fid;
}

fn begin_scope() {
    compilers[current_compiler].scope_depth += 1;
}

fn end_scope() {
    compilers[current_compiler].scope_depth -= 1;
    loop {
        let lc = compilers[current_compiler].local_count;
        if lc <= 0 { break; }
        if compilers[current_compiler].locals[lc - 1].depth <= compilers[current_compiler].scope_depth { break; }
        if compilers[current_compiler].locals[lc - 1].captured {
            emit_byte(OP_CLOSE_UPVALUE);
        } else {
            emit_byte(OP_POP);
        }
        compilers[current_compiler].local_count = lc - 1;
    }
}

// --- names and scopes ----------------------------------------------------

fn token_id(name: Token) -> i32 {
    return copy_string(token_text(name));
}

fn identifier_constant_id(id: i32) -> u8 {
    return make_constant(Value.Str { id: id });
}

fn identifier_constant(name: Token) -> u8 {
    return identifier_constant_id(token_id(name));
}

fn resolve_local(compiler_idx: i32, name_id: i32) -> i32 {
    var i = compilers[compiler_idx].local_count - 1;
    while i >= 0 {
        let local = compilers[compiler_idx].locals[i];
        if local.name_id == name_id {
            if local.depth == -1 {
                error("Can't read local variable in its own initializer.");
            }
            return i;
        }
        i -= 1;
    }
    return -1;
}

fn add_upvalue(compiler_idx: i32, index: u8, is_local: bool) -> i32 {
    let fid = compilers[compiler_idx].function;
    let count = funs[fid].upvalue_count;
    var i = 0;
    while i < count {
        let uv = compilers[compiler_idx].upvalues[i];
        if uv.index == index && uv.is_local == is_local { return i as i32; }
        i += 1;
    }
    if count == 256 {
        error("Too many closure variables in function.");
        return 0;
    }
    compilers[compiler_idx].upvalues[count].index = index;
    compilers[compiler_idx].upvalues[count].is_local = is_local;
    funs[fid].upvalue_count = count + 1;
    return count;
}

recursive fn resolve_upvalue(compiler_idx: i32, name_id: i32) -> i32 {
    let enc = compilers[compiler_idx].enclosing;
    if enc < 0 { return -1; }
    let local = resolve_local(enc, name_id);
    if local != -1 {
        compilers[enc].locals[local].captured = true;
        return add_upvalue(compiler_idx, local as u8, true);
    }
    let up = resolve_upvalue(enc, name_id);
    if up != -1 {
        return add_upvalue(compiler_idx, up as u8, false);
    }
    return -1;
}

fn add_local_id(name_id: i32) {
    let lc = compilers[current_compiler].local_count;
    if lc == 256 {
        error("Too many local variables in function.");
        return;
    }
    compilers[current_compiler].locals[lc].name_id = name_id;
    compilers[current_compiler].locals[lc].depth = -1;
    compilers[current_compiler].locals[lc].captured = false;
    compilers[current_compiler].local_count = lc + 1;
}

fn add_local(name: Token) {
    add_local_id(token_id(name));
}

fn declare_variable() {
    if compilers[current_compiler].scope_depth == 0 { return; }
    let name_id = token_id(parser_prev);
    var i = compilers[current_compiler].local_count - 1;
    while i >= 0 {
        let local = compilers[current_compiler].locals[i];
        if local.depth != -1 && local.depth < compilers[current_compiler].scope_depth { break; }
        if local.name_id == name_id {
            error("Already a variable with this name in this scope.");
        }
        i -= 1;
    }
    add_local_id(name_id);
}

fn parse_variable(message: const u8[:]) -> u8 {
    consume(TK_IDENTIFIER, message);
    declare_variable();
    if compilers[current_compiler].scope_depth > 0 { return 0; }
    return identifier_constant(parser_prev);
}

fn mark_initialized() {
    if compilers[current_compiler].scope_depth == 0 { return; }
    let lc = compilers[current_compiler].local_count;
    compilers[current_compiler].locals[lc - 1].depth = compilers[current_compiler].scope_depth;
}

fn define_variable(global: u8) {
    if compilers[current_compiler].scope_depth > 0 {
        mark_initialized();
        return;
    }
    emit_bytes(OP_DEFINE_GLOBAL, global);
}

// --- expressions ---------------------------------------------------------

fn precedence_of(kind: i32) -> i32 {
    if kind == TK_LEFT_PAREN { return PREC_CALL; }
    if kind == TK_DOT { return PREC_CALL; }
    if kind == TK_MINUS { return PREC_TERM; }
    if kind == TK_PLUS { return PREC_TERM; }
    if kind == TK_SLASH { return PREC_FACTOR; }
    if kind == TK_STAR { return PREC_FACTOR; }
    if kind == TK_BANG_EQUAL { return PREC_EQUALITY; }
    if kind == TK_EQUAL_EQUAL { return PREC_EQUALITY; }
    if kind == TK_GREATER { return PREC_COMPARISON; }
    if kind == TK_GREATER_EQUAL { return PREC_COMPARISON; }
    if kind == TK_LESS { return PREC_COMPARISON; }
    if kind == TK_LESS_EQUAL { return PREC_COMPARISON; }
    if kind == TK_AND { return PREC_AND; }
    if kind == TK_OR { return PREC_OR; }
    return PREC_NONE;
}

recursive fn argument_list() -> u8 {
    var arg_count: i32 = 0;
    if !check_kind(TK_RIGHT_PAREN) {
        loop {
            expression();
            if arg_count == 255 {
                error("Can't have more than 255 arguments.");
            }
            arg_count += 1;
            if !match_tok(TK_COMMA) { break; }
        }
    }
    consume(TK_RIGHT_PAREN, "Expect ')' after arguments.");
    return arg_count as u8;
}

recursive fn and_(can_assign: bool) {
    let end_jump = emit_jump(OP_JUMP_IF_FALSE);
    emit_byte(OP_POP);
    parse_precedence(PREC_AND);
    patch_jump(end_jump);
}

recursive fn binary(can_assign: bool) {
    let op = parser_prev.kind;
    let rule_prec = precedence_of(op);
    parse_precedence(rule_prec + 1);
    if op == TK_BANG_EQUAL {
        emit_bytes(OP_EQUAL, OP_NOT);
    } else if op == TK_EQUAL_EQUAL {
        emit_byte(OP_EQUAL);
    } else if op == TK_GREATER {
        emit_byte(OP_GREATER);
    } else if op == TK_GREATER_EQUAL {
        emit_bytes(OP_LESS, OP_NOT);
    } else if op == TK_LESS {
        emit_byte(OP_LESS);
    } else if op == TK_LESS_EQUAL {
        emit_bytes(OP_GREATER, OP_NOT);
    } else if op == TK_PLUS {
        emit_byte(OP_ADD);
    } else if op == TK_MINUS {
        emit_byte(OP_SUBTRACT);
    } else if op == TK_STAR {
        emit_byte(OP_MULTIPLY);
    } else if op == TK_SLASH {
        emit_byte(OP_DIVIDE);
    }
}

recursive fn call_rule(can_assign: bool) {
    let arg_count = argument_list();
    emit_bytes(OP_CALL, arg_count);
}

recursive fn literal(can_assign: bool) {
    if parser_prev.kind == TK_FALSE {
        emit_byte(OP_FALSE);
    } else if parser_prev.kind == TK_NIL {
        emit_byte(OP_NIL);
    } else if parser_prev.kind == TK_TRUE {
        emit_byte(OP_TRUE);
    }
}

fn number_literal(can_assign: bool) {
    let value, ok = parse_flt(token_text(parser_prev));
    emit_constant(Value.Num { n: value });
}

recursive fn or_(can_assign: bool) {
    let else_jump = emit_jump(OP_JUMP_IF_FALSE);
    let end_jump = emit_jump(OP_JUMP);
    patch_jump(else_jump);
    emit_byte(OP_POP);
    parse_precedence(PREC_OR);
    patch_jump(end_jump);
}

fn string_literal(can_assign: bool) {
    let tok = parser_prev;
    let text = source_store[tok.start + 1..tok.start + tok.len - 1];
    let id = copy_string(text);
    emit_constant(Value.Str { id: id });
}

recursive fn named_variable(name_id: i32, can_assign: bool) {
    var arg: i32 = 0;
    var get_op: u8 = OP_GET_GLOBAL;
    var set_op: u8 = OP_SET_GLOBAL;
    arg = resolve_local(current_compiler, name_id);
    if arg != -1 {
        get_op = OP_GET_LOCAL;
        set_op = OP_SET_LOCAL;
    } else {
        arg = resolve_upvalue(current_compiler, name_id);
        if arg != -1 {
            get_op = OP_GET_UPVALUE;
            set_op = OP_SET_UPVALUE;
        } else {
            arg = identifier_constant_id(name_id);
            get_op = OP_GET_GLOBAL;
            set_op = OP_SET_GLOBAL;
        }
    }
    if can_assign && match_tok(TK_EQUAL) {
        expression();
        emit_bytes(set_op, arg as u8);
    } else {
        emit_bytes(get_op, arg as u8);
    }
}

recursive fn variable(can_assign: bool) {
    named_variable(token_id(parser_prev), can_assign);
}

recursive fn dot(can_assign: bool) {
    consume(TK_IDENTIFIER, "Expect property name after '.'.");
    let name = identifier_constant(parser_prev);
    if can_assign && match_tok(TK_EQUAL) {
        expression();
        emit_bytes(OP_SET_PROPERTY, name);
    } else if match_tok(TK_LEFT_PAREN) {
        let arg_count = argument_list();
        emit_bytes(OP_INVOKE, name);
        emit_byte(arg_count);
    } else {
        emit_bytes(OP_GET_PROPERTY, name);
    }
}

recursive fn this_(can_assign: bool) {
    if current_class < 0 {
        error("Can't use 'this' outside of a class.");
        return;
    }
    named_variable(copy_string("this"), false);
}

recursive fn super_(can_assign: bool) {
    if current_class < 0 {
        error("Can't use 'super' outside of a class.");
    } else if !class_compilers[current_class].has_superclass {
        error("Can't use 'super' in a class with no superclass.");
    }
    consume(TK_DOT, "Expect '.' after 'super'.");
    consume(TK_IDENTIFIER, "Expect superclass method name.");
    let name = identifier_constant(parser_prev);
    named_variable(copy_string("this"), false);
    if match_tok(TK_LEFT_PAREN) {
        let arg_count = argument_list();
        named_variable(copy_string("super"), false);
        emit_bytes(OP_SUPER_INVOKE, name);
        emit_byte(arg_count);
    } else {
        named_variable(copy_string("super"), false);
        emit_bytes(OP_GET_SUPER, name);
    }
}

recursive fn grouping(can_assign: bool) {
    expression();
    consume(TK_RIGHT_PAREN, "Expect ')' after expression.");
}

recursive fn unary(can_assign: bool) {
    let op = parser_prev.kind;
    parse_precedence(PREC_UNARY);
    if op == TK_BANG {
        emit_byte(OP_NOT);
    } else if op == TK_MINUS {
        emit_byte(OP_NEGATE);
    }
}

recursive fn parse_precedence(precedence: i32) {
    advance();
    let kind = parser_prev.kind;
    if kind == TK_LEFT_PAREN {
        grouping(precedence <= PREC_ASSIGNMENT);
    } else if kind == TK_MINUS || kind == TK_BANG {
        unary(precedence <= PREC_ASSIGNMENT);
    } else if kind == TK_IDENTIFIER {
        variable(precedence <= PREC_ASSIGNMENT);
    } else if kind == TK_THIS {
        this_(precedence <= PREC_ASSIGNMENT);
    } else if kind == TK_SUPER {
        super_(precedence <= PREC_ASSIGNMENT);
    } else if kind == TK_STRING {
        string_literal(precedence <= PREC_ASSIGNMENT);
    } else if kind == TK_NUMBER {
        number_literal(precedence <= PREC_ASSIGNMENT);
    } else if kind == TK_FALSE || kind == TK_NIL || kind == TK_TRUE {
        literal(precedence <= PREC_ASSIGNMENT);
    } else {
        error("Expect expression.");
        return;
    }

    let can_assign = precedence <= PREC_ASSIGNMENT;
    while precedence <= precedence_of(parser_cur.kind) {
        advance();
        let op = parser_prev.kind;
        if op == TK_LEFT_PAREN {
            call_rule(can_assign);
        } else if op == TK_DOT {
            dot(can_assign);
        } else if op == TK_AND {
            and_(can_assign);
        } else if op == TK_OR {
            or_(can_assign);
        } else {
            binary(can_assign);
        }
    }

    if can_assign && match_tok(TK_EQUAL) {
        error("Invalid assignment target.");
    }
}

recursive fn expression() {
    parse_precedence(PREC_ASSIGNMENT);
}

// --- declarations and statements ----------------------------------------

recursive fn parse_block() {
    while !check_kind(TK_RIGHT_BRACE) && !check_kind(TK_EOF) {
        declaration();
    }
    consume(TK_RIGHT_BRACE, "Expect '}' after block.");
}

recursive fn function(ftype: i32) {
    let idx = begin_compiler(ftype);
    begin_scope();

    consume(TK_LEFT_PAREN, "Expect '(' after function name.");
    if !check_kind(TK_RIGHT_PAREN) {
        loop {
            let fid = compilers[idx].function;
            funs[fid].arity += 1;
            if funs[fid].arity > 255 {
                error_at_current("Can't have more than 255 parameters.");
            }
            let constant = parse_variable("Expect parameter name.");
            define_variable(constant);
            if !match_tok(TK_COMMA) { break; }
        }
    }
    consume(TK_RIGHT_PAREN, "Expect ')' after parameters.");
    consume(TK_LEFT_BRACE, "Expect '{' before function body.");
    parse_block();

    let fid = end_compiler();
    emit_bytes(OP_CLOSURE, make_constant(Value.Fun { id: fid }));

    let upc = funs[fid].upvalue_count;
    var i = 0;
    while i < upc {
        if compilers[idx].upvalues[i].is_local {
            emit_byte(1);
        } else {
            emit_byte(0);
        }
        emit_byte(compilers[idx].upvalues[i].index);
        i += 1;
    }
}

fn push_class_compiler() -> i32 {
    let idx = class_depth;
    if idx >= class_compilers.len {
        class_compilers.push(ClassCompiler { .. });
    }
    class_compilers[idx].enclosing = current_class;
    class_compilers[idx].has_superclass = false;
    class_depth += 1;
    current_class = idx;
    return idx;
}

fn pop_class_compiler() {
    let idx = current_class;
    current_class = class_compilers[idx].enclosing;
    class_depth -= 1;
}

recursive fn method() {
    consume(TK_IDENTIFIER, "Expect method name.");
    let constant = identifier_constant(parser_prev);
    let tok = parser_prev;
    var ftype = TYPE_METHOD;
    if tok.len == 4 && token_text(tok) == "init" {
        ftype = TYPE_INITIALIZER;
    }
    function(ftype);
    emit_bytes(OP_METHOD, constant);
}

recursive fn class_declaration() {
    consume(TK_IDENTIFIER, "Expect class name.");
    let class_tok = parser_prev;
    let class_name_id = token_id(class_tok);
    let name_constant = identifier_constant(class_tok);
    declare_variable();

    emit_bytes(OP_CLASS, name_constant);
    define_variable(name_constant);

    push_class_compiler();

    if match_tok(TK_LESS) {
        consume(TK_IDENTIFIER, "Expect superclass name.");
        let super_name_id = token_id(parser_prev);
        variable(false);

        if super_name_id == class_name_id {
            error("A class can't inherit from itself.");
        }

        begin_scope();
        add_local_id(copy_string("super"));
        define_variable(0);

        named_variable(class_name_id, false);
        emit_byte(OP_INHERIT);
        class_compilers[current_class].has_superclass = true;
    }

    named_variable(class_name_id, false);
    consume(TK_LEFT_BRACE, "Expect '{' before class body.");

    while !check_kind(TK_RIGHT_BRACE) && !check_kind(TK_EOF) {
        method();
    }

    consume(TK_RIGHT_BRACE, "Expect '}' after class body.");
    emit_byte(OP_POP);

    if class_compilers[current_class].has_superclass {
        end_scope();
    }
    pop_class_compiler();
}

recursive fn fun_declaration() {
    let global = parse_variable("Expect function name.");
    mark_initialized();
    function(TYPE_FUNCTION);
    define_variable(global);
}

fn var_declaration() {
    let global = parse_variable("Expect variable name.");
    if match_tok(TK_EQUAL) {
        expression();
    } else {
        emit_byte(OP_NIL);
    }
    consume(TK_SEMICOLON, "Expect ';' after variable declaration.");
    define_variable(global);
}

fn expression_statement() {
    expression();
    consume(TK_SEMICOLON, "Expect ';' after expression.");
    emit_byte(OP_POP);
}

recursive fn for_statement() {
    begin_scope();
    consume(TK_LEFT_PAREN, "Expect '(' after 'for'.");
    if match_tok(TK_SEMICOLON) {
        // no initializer
    } else if match_tok(TK_VAR) {
        var_declaration();
    } else {
        expression_statement();
    }

    var loop_start = funs[current_function()].code_len;
    var exit_jump: i32 = -1;
    if !match_tok(TK_SEMICOLON) {
        expression();
        consume(TK_SEMICOLON, "Expect ';' after loop condition.");
        exit_jump = emit_jump(OP_JUMP_IF_FALSE);
        emit_byte(OP_POP);
    }

    if !match_tok(TK_RIGHT_PAREN) {
        let body_jump = emit_jump(OP_JUMP);
        let increment_start = funs[current_function()].code_len;
        expression();
        emit_byte(OP_POP);
        consume(TK_RIGHT_PAREN, "Expect ')' after for clauses.");
        emit_loop(loop_start);
        loop_start = increment_start;
        patch_jump(body_jump);
    }

    statement();
    emit_loop(loop_start);

    if exit_jump != -1 {
        patch_jump(exit_jump);
        emit_byte(OP_POP);
    }
    end_scope();
}

recursive fn if_statement() {
    consume(TK_LEFT_PAREN, "Expect '(' after 'if'.");
    expression();
    consume(TK_RIGHT_PAREN, "Expect ')' after condition.");

    let then_jump = emit_jump(OP_JUMP_IF_FALSE);
    emit_byte(OP_POP);
    statement();

    let else_jump = emit_jump(OP_JUMP);
    patch_jump(then_jump);
    emit_byte(OP_POP);

    if match_tok(TK_ELSE) { statement(); }
    patch_jump(else_jump);
}

fn print_statement() {
    expression();
    consume(TK_SEMICOLON, "Expect ';' after value.");
    emit_byte(OP_PRINT);
}

fn return_statement() {
    if compilers[current_compiler].ftype == TYPE_SCRIPT {
        error("Can't return from top-level code.");
    }
    if match_tok(TK_SEMICOLON) {
        emit_return();
    } else {
        if compilers[current_compiler].ftype == TYPE_INITIALIZER {
            error("Can't return a value from an initializer.");
        }
        expression();
        consume(TK_SEMICOLON, "Expect ';' after return value.");
        emit_byte(OP_RETURN);
    }
}

recursive fn while_statement() {
    let loop_start = funs[current_function()].code_len;
    consume(TK_LEFT_PAREN, "Expect '(' after 'while'.");
    expression();
    consume(TK_RIGHT_PAREN, "Expect ')' after condition.");

    let exit_jump = emit_jump(OP_JUMP_IF_FALSE);
    emit_byte(OP_POP);
    statement();
    emit_loop(loop_start);

    patch_jump(exit_jump);
    emit_byte(OP_POP);
}

fn synchronize() {
    parser_panic = false;
    while parser_cur.kind != TK_EOF {
        if parser_prev.kind == TK_SEMICOLON { return; }
        let k = parser_cur.kind;
        if k == TK_CLASS || k == TK_FUN || k == TK_VAR || k == TK_FOR || k == TK_IF ||
           k == TK_WHILE || k == TK_PRINT || k == TK_RETURN {
            return;
        }
        advance();
    }
}

recursive fn declaration() {
    if match_tok(TK_CLASS) {
        class_declaration();
    } else if match_tok(TK_FUN) {
        fun_declaration();
    } else if match_tok(TK_VAR) {
        var_declaration();
    } else {
        statement();
    }
    if parser_panic { synchronize(); }
}

recursive fn statement() {
    if match_tok(TK_PRINT) {
        print_statement();
    } else if match_tok(TK_FOR) {
        for_statement();
    } else if match_tok(TK_IF) {
        if_statement();
    } else if match_tok(TK_RETURN) {
        return_statement();
    } else if match_tok(TK_WHILE) {
        while_statement();
    } else if match_tok(TK_LEFT_BRACE) {
        begin_scope();
        parse_block();
        end_scope();
    } else {
        expression_statement();
    }
}

fn compile_source(base: i64, length: i64) -> i32 {
    init_scanner(base, length);
    compiler_depth = 0;
    current_compiler = -1;
    class_depth = 0;
    current_class = -1;
    class_compilers.clear();
    parser_prev = Token { .. };
    parser_cur = Token { .. };
    parser_had_error = false;
    parser_panic = false;
    let first_fid = funs.len as i32;
    begin_compiler(TYPE_SCRIPT);
    advance();
    while !match_tok(TK_EOF) {
        declaration();
    }
    let fid = end_compiler();
    compilers.clear();
    compiler_depth = 0;
    current_compiler = -1;
    class_depth = 0;
    current_class = -1;
    class_compilers.clear();
    if parser_had_error {
        clear_compile_chunks();
        return -1;
    }
    flatten_functions(first_fid);
    clear_compile_chunks();
    return fid;
}
