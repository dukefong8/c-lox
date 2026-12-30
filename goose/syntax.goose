// Shared lexical/parser token definitions and VM opcode constants.

import std;

const SCAN_ERR_UNEXPECTED: u8 = 1;
const SCAN_ERR_UNTERMINATED_STRING: u8 = 2;

struct Token {
    kind: i32 = 0,
    start: i64 = 0,
    len: i64 = 0,
    line: i32 = 1,
    err: u8 = 0,
}

type Tok = Token;

// --- token kinds ---------------------------------------------------------

const TK_LEFT_PAREN: i32 = 1;
const TK_RIGHT_PAREN: i32 = 2;
const TK_LEFT_BRACE: i32 = 3;
const TK_RIGHT_BRACE: i32 = 4;
const TK_COMMA: i32 = 5;
const TK_DOT: i32 = 6;
const TK_MINUS: i32 = 7;
const TK_PLUS: i32 = 8;
const TK_SEMICOLON: i32 = 9;
const TK_SLASH: i32 = 10;
const TK_STAR: i32 = 11;
const TK_BANG: i32 = 12;
const TK_BANG_EQUAL: i32 = 13;
const TK_EQUAL: i32 = 14;
const TK_EQUAL_EQUAL: i32 = 15;
const TK_GREATER: i32 = 16;
const TK_GREATER_EQUAL: i32 = 17;
const TK_LESS: i32 = 18;
const TK_LESS_EQUAL: i32 = 19;
const TK_IDENTIFIER: i32 = 20;
const TK_STRING: i32 = 21;
const TK_NUMBER: i32 = 22;
const TK_AND: i32 = 23;
const TK_CLASS: i32 = 24;
const TK_ELSE: i32 = 25;
const TK_FALSE: i32 = 26;
const TK_FOR: i32 = 27;
const TK_FUN: i32 = 28;
const TK_IF: i32 = 29;
const TK_NIL: i32 = 30;
const TK_OR: i32 = 31;
const TK_PRINT: i32 = 32;
const TK_RETURN: i32 = 33;
const TK_SUPER: i32 = 34;
const TK_THIS: i32 = 35;
const TK_TRUE: i32 = 36;
const TK_VAR: i32 = 37;
const TK_WHILE: i32 = 38;
const TK_ERROR: i32 = 39;
const TK_EOF: i32 = 40;

// --- precedence ----------------------------------------------------------

const PREC_NONE: i32 = 0;
const PREC_ASSIGNMENT: i32 = 1;
const PREC_OR: i32 = 2;
const PREC_AND: i32 = 3;
const PREC_EQUALITY: i32 = 4;
const PREC_COMPARISON: i32 = 5;
const PREC_TERM: i32 = 6;
const PREC_FACTOR: i32 = 7;
const PREC_UNARY: i32 = 8;
const PREC_CALL: i32 = 9;
const PREC_PRIMARY: i32 = 10;

// --- opcodes -------------------------------------------------------------

const OP_CONSTANT: u8 = 0;
const OP_NIL: u8 = 1;
const OP_TRUE: u8 = 2;
const OP_FALSE: u8 = 3;
const OP_POP: u8 = 4;
const OP_GET_LOCAL: u8 = 5;
const OP_SET_LOCAL: u8 = 6;
const OP_GET_GLOBAL: u8 = 7;
const OP_DEFINE_GLOBAL: u8 = 8;
const OP_SET_GLOBAL: u8 = 9;
const OP_GET_UPVALUE: u8 = 10;
const OP_SET_UPVALUE: u8 = 11;
const OP_EQUAL: u8 = 12;
const OP_GREATER: u8 = 13;
const OP_LESS: u8 = 14;
const OP_ADD: u8 = 15;
const OP_SUBTRACT: u8 = 16;
const OP_MULTIPLY: u8 = 17;
const OP_DIVIDE: u8 = 18;
const OP_NOT: u8 = 19;
const OP_NEGATE: u8 = 20;
const OP_PRINT: u8 = 21;
const OP_JUMP: u8 = 22;
const OP_JUMP_IF_FALSE: u8 = 23;
const OP_LOOP: u8 = 24;
const OP_CALL: u8 = 25;
const OP_CLOSURE: u8 = 26;
const OP_CLOSE_UPVALUE: u8 = 27;
const OP_RETURN: u8 = 28;
const OP_GET_PROPERTY: u8 = 29;
const OP_SET_PROPERTY: u8 = 30;
const OP_GET_SUPER: u8 = 31;
const OP_CLASS: u8 = 32;
const OP_INHERIT: u8 = 33;
const OP_METHOD: u8 = 34;
const OP_INVOKE: u8 = 35;
const OP_SUPER_INVOKE: u8 = 36;

const TYPE_FUNCTION: i32 = 0;
const TYPE_SCRIPT: i32 = 1;
const TYPE_METHOD: i32 = 2;
const TYPE_INITIALIZER: i32 = 3;
