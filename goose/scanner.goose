// Lox scanner, operating on source_store[base..base+len].

import std;
import os;
import .state;
import .syntax;

var scan_base: i64 = 0;
var scan_end: i64 = 0;
var scan_start: i64 = 0;
var scan_cur: i64 = 0;
var scan_line: i32 = 1;

fn init_scanner(base: i64, length: i64) {
    scan_base = base;
    scan_end = base + length;
    scan_start = base;
    scan_cur = base;
    scan_line = 1;
}

fn token_text(t: Token) -> const u8[:] {
    return source_store[t.start..t.start + t.len];
}

fn scan_at_end() -> bool {
    return scan_cur >= scan_end || source_store[scan_cur] == 0;
}

fn scan_make(kind: i32) -> Token {
    return Token { kind: kind, start: scan_start, len: scan_cur - scan_start, line: scan_line };
}

fn scan_error(message_code: u8) -> Token {
    return Token { kind: TK_ERROR, start: scan_start, len: 0, line: scan_line, err: message_code };
}

fn scan_error_message(code: u8) -> const u8[:] {
    if code == SCAN_ERR_UNTERMINATED_STRING {
        return "Unterminated string.";
    }
    return "Unexpected character.";
}

fn report_token_error(token: Token, message: const u8[:]) {
    var b: u8[>..] = [];
    format(b, "[line ", token.line, "] Error");
    if token.kind == TK_EOF {
        b.append(" at end");
    } else if token.kind != TK_ERROR {
        b.append(" at '");
        b.append(source_store[token.start..token.start + token.len]);
        b.append("'");
    }
    format(b, ": ", message, "\n");
    write_stderr(b);
}

fn scan_advance() -> u8 {
    let c = source_store[scan_cur];
    scan_cur += 1;
    return c;
}

fn scan_peek() -> u8 {
    if scan_at_end() { return 0; }
    return source_store[scan_cur];
}

fn scan_peek_next() -> u8 {
    if scan_at_end() { return 0; }
    if scan_cur + 1 >= scan_end { return 0; }
    return source_store[scan_cur + 1];
}

fn scan_match(expected: u8) -> bool {
    if scan_at_end() { return false; }
    if source_store[scan_cur] != expected { return false; }
    scan_cur += 1;
    return true;
}

fn scan_is_digit(c: u8) -> bool {
    return c >= '0' && c <= '9';
}

fn scan_is_alpha(c: u8) -> bool {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_';
}

fn skip_whitespace() {
    loop {
        if scan_at_end() { return; }
        let c = scan_peek();
        if c == ' ' || c == '\r' || c == '\t' {
            scan_advance();
        } else if c == '\n' {
            scan_line += 1;
            scan_advance();
        } else if c == '/' && scan_peek_next() == '/' {
            while scan_peek() != '\n' && !scan_at_end() { scan_advance(); }
        } else {
            return;
        }
    }
}

fn scan_string() -> Token {
    while scan_peek() != '"' && !scan_at_end() {
        if scan_peek() == '\n' { scan_line += 1; }
        scan_advance();
    }
    if scan_at_end() { return scan_error(SCAN_ERR_UNTERMINATED_STRING); }
    scan_advance();
    return scan_make(TK_STRING);
}

fn scan_number() -> Token {
    while scan_is_digit(scan_peek()) { scan_advance(); }
    if scan_peek() == '.' && scan_is_digit(scan_peek_next()) {
        scan_advance();
        while scan_is_digit(scan_peek()) { scan_advance(); }
    }
    return scan_make(TK_NUMBER);
}

fn identifier_type() -> i32 {
    let word = source_store[scan_start..scan_cur];
    if word == "and" { return TK_AND; }
    if word == "class" { return TK_CLASS; }
    if word == "else" { return TK_ELSE; }
    if word == "false" { return TK_FALSE; }
    if word == "for" { return TK_FOR; }
    if word == "fun" { return TK_FUN; }
    if word == "if" { return TK_IF; }
    if word == "nil" { return TK_NIL; }
    if word == "or" { return TK_OR; }
    if word == "print" { return TK_PRINT; }
    if word == "return" { return TK_RETURN; }
    if word == "super" { return TK_SUPER; }
    if word == "this" { return TK_THIS; }
    if word == "true" { return TK_TRUE; }
    if word == "var" { return TK_VAR; }
    if word == "while" { return TK_WHILE; }
    return TK_IDENTIFIER;
}

fn scan_identifier() -> Token {
    while scan_is_alpha(scan_peek()) || scan_is_digit(scan_peek()) { scan_advance(); }
    return scan_make(identifier_type());
}

fn scan_token() -> Token {
    skip_whitespace();
    scan_start = scan_cur;
    if scan_at_end() { return scan_make(TK_EOF); }
    let c = scan_advance();
    if scan_is_alpha(c) { return scan_identifier(); }
    if scan_is_digit(c) { return scan_number(); }
    if c == '(' { return scan_make(TK_LEFT_PAREN); }
    if c == ')' { return scan_make(TK_RIGHT_PAREN); }
    if c == '{' { return scan_make(TK_LEFT_BRACE); }
    if c == '}' { return scan_make(TK_RIGHT_BRACE); }
    if c == ';' { return scan_make(TK_SEMICOLON); }
    if c == ',' { return scan_make(TK_COMMA); }
    if c == '.' { return scan_make(TK_DOT); }
    if c == '-' { return scan_make(TK_MINUS); }
    if c == '+' { return scan_make(TK_PLUS); }
    if c == '/' { return scan_make(TK_SLASH); }
    if c == '*' { return scan_make(TK_STAR); }
    if c == '!' {
        if scan_match('=') { return scan_make(TK_BANG_EQUAL); }
        return scan_make(TK_BANG);
    }
    if c == '=' {
        if scan_match('=') { return scan_make(TK_EQUAL_EQUAL); }
        return scan_make(TK_EQUAL);
    }
    if c == '<' {
        if scan_match('=') { return scan_make(TK_LESS_EQUAL); }
        return scan_make(TK_LESS);
    }
    if c == '>' {
        if scan_match('=') { return scan_make(TK_GREATER_EQUAL); }
        return scan_make(TK_GREATER);
    }
    if c == '"' { return scan_string(); }
    return scan_error(SCAN_ERR_UNEXPECTED);
}
