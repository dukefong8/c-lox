#include "cgen.h"
#include "debug.h"
#include "object.h"
#include "value.h"
#include <stdio.h>
#include <string.h>

typedef Slice(int) IntList;

typedef Slice(bool) BoolList;

typedef struct {
  int funcId;
  IntList *uids;
} CgenEnv;

typedef Slice(CgenEnv) CgenEnvList;

typedef struct CgenClassCtx {
  bool hasSuperclass;
  int thisUid;
  int superUid;
  struct CgenClassCtx *enclosing;
} CgenClassCtx;

typedef struct {
  Arena *arena;
  FILE *out;
  // Per-uid tables (index uid-1): declaring function, script-direct global,
  // captured-by-nested-function, source token (for names).
  IntList *uidFunc;
  BoolList *uidGlobal;
  BoolList *uidCaptured;
  TokenList *uidToken;
  // Variable-use records for capture analysis: (uid, using function).
  IntList *useUid;
  IntList *useFunc;
  // Function nesting: parent funcId per fid (index fid-1), script is 0.
  IntList *funcParent;
  // Bytecode-compatibility resource limits, per function (script is 0):
  // constants in the chunk, active local slots, and upvalue uids.
  IntList *constCounts;
  IntList *localCounts;
  CgenEnvList *upvals;
  // Emit state: environments and the function being emitted (0 = script).
  CgenEnvList *envs;
  CgenClassCtx *currentClass;
  int uid;
  int funcCount;
  int clockUid;
  int emitFunc;
  bool emitInitializer;
  bool hadError;
  bool clockDeclared;
} CGen;

static void cgen_error(CGen *g, int line, const char *message) {
  fprintf(stderr, "[line %d] Error: %s\n", line, message);
  g->hadError = true;
}

// Token-aware variant, matching the VM's errorAt(): include the offending
// lexeme (or "at end") so diagnostics line up with the book's expected text.
static void cgen_error_at(CGen *g, Token *token, const char *message) {
  fprintf(stderr, "[line %d] Error", token->line);

  if (token->type == TOKEN_EOF) {
    fprintf(stderr, " at end");
  } else if (token->type == TOKEN_ERROR) {
  } else {
    fprintf(stderr, " at '%.*s'", token->length, token->start);
  }

  fprintf(stderr, ": %s\n", message);
  g->hadError = true;
}

// Allocate a fresh uid, recording its declaring function (-1 unknown, used
// for lowered temps that never cross function boundaries).
static int new_uid(CGen *g, int funcId, Token token, bool isGlobal) {
  int uid = ++g->uid;
  *Push(g->arena, g->uidFunc) = funcId;
  *Push(g->arena, g->uidGlobal) = isGlobal;
  *Push(g->arena, g->uidCaptured) = (bool)false;
  *Push(g->arena, g->uidToken) = token;
  return uid;
}

static int uid_func(CGen *g, int uid) {
  if (uid <= 0 || uid > (int)g->uidFunc->len)
    return -1;
  return g->uidFunc->data[uid - 1];
}

static bool uid_is_global(CGen *g, int uid) {
  if (uid <= 0 || uid > (int)g->uidGlobal->len)
    return false;
  return g->uidGlobal->data[uid - 1];
}

static bool uid_is_boxed(CGen *g, int uid) {
  if (uid <= 0 || uid > (int)g->uidCaptured->len)
    return false;
  return g->uidCaptured->data[uid - 1];
}

// Reserve a new function id and its per-function bytecode-limit state.
// Slot 0 of every clox compiler is reserved for `this` (methods) or a
// synthetic empty local (functions and the script).
static int begin_function(CGen *g, int parentFunc) {
  int fid = ++g->funcCount;
  *Push(g->arena, g->funcParent) = parentFunc;
  *Push(g->arena, g->constCounts) = 0;
  *Push(g->arena, g->localCounts) = 1;
  CgenEnv e = {fid, New(g->arena, IntList, 1)};
  *Push(g->arena, g->upvals) = e;
  return fid;
}

// clox's makeConstant(): one chunk holds at most 256 constants; the 257th
// reports at the token that produced it.
static void add_constant(CGen *g, int funcId, Token token) {
  if (g->hadError)
    return;
  if (funcId < 0 || funcId >= (int)g->constCounts->len)
    return;
  int *count = &g->constCounts->data[funcId];
  if (*count >= 256) {
    cgen_error_at(g, &token, "Too many constants in one chunk.");
    return;
  }
  (*count)++;
}

static IntList *upvals_of(CGen *g, int funcId) {
  for (isize i = 0; i < g->upvals->len; i++) {
    if (g->upvals->data[i].funcId == funcId)
      return g->upvals->data[i].uids;
  }
  CgenEnv e = {funcId, New(g->arena, IntList, 1)};
  *Push(g->arena, g->upvals) = e;
  return g->upvals->data[g->upvals->len - 1].uids;
}

static int upvalue_count(CGen *g, int funcId) {
  for (isize i = 0; i < g->upvals->len; i++) {
    if (g->upvals->data[i].funcId == funcId)
      return (int)g->upvals->data[i].uids->len;
  }
  return 0;
}

// Mirror resolveUpvalue(): every function between the use and the
// declaration captures the variable once; adding a 257th distinct upvalue
// reports at the referring token. Outer ancestors are added first, matching
// clox's recursive resolution order.
static void add_upvalue_chain(CGen *g, int fid, int declFunc, int uid,
                              Token *token) {
  if (g->hadError || fid <= 0 || fid == declFunc)
    return;
  int parent = g->funcParent->data[fid - 1];
  add_upvalue_chain(g, parent, declFunc, uid, token);
  if (g->hadError)
    return;
  IntList *uv = upvals_of(g, fid);
  for (isize i = 0; i < uv->len; i++) {
    if (uv->data[i] == uid)
      return;
  }
  if (uv->len >= 256) {
    cgen_error_at(g, token, "Too many closure variables in function.");
    return;
  }
  *Push(g->arena, uv) = uid;
}

// Mirror clox namedVariable()'s compile-time limit effects: local/upvalue
// references may grow a closure's upvalue table, while global references
// add the name to the current chunk's constant pool.
static void check_variable_reference(CGen *g, int uid, int declFunc,
                                     int userFunc, Token *token) {
  if (g->hadError)
    return;
  if (uid >= 0 && !uid_is_global(g, uid) && declFunc != userFunc) {
    add_upvalue_chain(g, userFunc, declFunc, uid, token);
  } else if (uid < 0 || uid_is_global(g, uid)) {
    add_constant(g, userFunc, *token);
  }
}

// ---- L_res / L_flat IR: resolved core AST ----

typedef struct RExpr RExpr;
typedef struct RStmt RStmt;

typedef Slice(RExpr *) RExprList;

typedef Slice(RStmt *) RStmtList;

// clang-format off
datatype(RExpr,
  (RLiteral, Value),
  (RVar, Token, int),
  (RAssign, Token, int, RExpr*),
  (RBinary, RExpr*, Token, RExpr*),
  (RGrouping, RExpr*),
  (RLogical, RExpr*, Token, RExpr*),
  (RUnary, Token, RExpr*),
  (RCall, RExpr*, Token, RExprList*),
  (RGet, RExpr*, Token),
  (RSet, RExpr*, Token, RExpr*, int),
  (RInvoke, RExpr*, Token, Token, RExprList*),
  (RSuper, Token, Token, int, int),
  (RSuperInvoke, Token, Token, Token, int, int, RExprList*)
);

typedef struct {
  Token name;
  int uid;
} CgenParam;

typedef Slice(CgenParam) CgenParamList;

typedef struct {
  Token name;
  int funcId;
  int thisUid;
  bool isInitializer;
  CgenParamList* params;
  RStmtList* body;
} CgenMethod;

typedef Slice(CgenMethod) CgenMethodList;

datatype(RStmt,
  (RBlock, RStmtList*),
  (RClass, Token, RExpr*, Token, CgenMethodList*, int, int),
  (RExpression, RExpr*),
  (RFunDecl, Token, int, int, CgenParamList*, RStmtList*),
  (RIf, RExpr*, RStmt*, RStmt*),
  (RPrint, RExpr*),
  (RReturn, Token, RExpr*),
  (RVarDecl, Token, int, RExpr*),
  (RWhile, RExpr*, RStmt*, RStmtList*)
);
// clang-format on

static RExpr *newRExpr(CGen *g, RExpr value) {
  return New(g->arena, RExpr, 1, &value);
}

static RStmt *newRStmt(CGen *g, RStmt value) {
  return New(g->arena, RStmt, 1, &value);
}

// ---- Pass 1: check-core (L_src -> L_core or error) ----

typedef struct {
  bool inFun;
  bool inClass;
  bool hasSuperclass;
  bool inInitializer;
} CheckCtx;

static void check_expr(CGen *g, Expr *e, CheckCtx ctx) {
  match(*e) {
    of(Literal, token, value) {
      (void)token;
      (void)value;
    }
    of(Assign, name, val) {
      (void)name;
      check_expr(g, *val, ctx);
    }
    of(Binary, left, op, right) {
      (void)op;
      check_expr(g, *left, ctx);
      check_expr(g, *right, ctx);
    }
    of(Call, callee, paren, args) {
      (void)paren;
      ExprList *callArgs = *args;
      check_expr(g, *callee, ctx);
      for (isize i = 0; i < callArgs->len; i++)
        check_expr(g, callArgs->data[i], ctx);
    }
    of(Get, object, name) {
      (void)name;
      check_expr(g, *object, ctx);
    }
    of(Grouping, inner) { check_expr(g, *inner, ctx); }
    of(Logical, left, op, right) {
      (void)op;
      check_expr(g, *left, ctx);
      check_expr(g, *right, ctx);
    }
    of(Set, object, name, value, endLine) {
      (void)name;
      (void)endLine;
      check_expr(g, *object, ctx);
      check_expr(g, *value, ctx);
    }
    of(Super, keyword, method) {
      (void)method;
      if (!ctx.inClass) {
        cgen_error_at(g, keyword, "Can't use 'super' outside of a class.");
      } else if (!ctx.hasSuperclass) {
        cgen_error_at(g, keyword,
                      "Can't use 'super' in a class with no superclass.");
      }
    }
    of(This, keyword) {
      if (!ctx.inClass) {
        cgen_error_at(g, keyword, "Can't use 'this' outside of a class.");
      }
    }
    of(Unary, op, right) {
      (void)op;
      check_expr(g, *right, ctx);
    }
    of(Variable, name) { (void)name; }
  }
}

static void check_stmt(CGen *g, Stmt *s, CheckCtx ctx) {
  match(*s) {
    of(Block, statements) {
      StmtList *body = *statements;
      for (isize i = 0; i < body->len; i++)
        check_stmt(g, body->data[i], ctx);
    }
    of(Class, name, superclass, methods) {
      (void)name;
      if (*superclass != NULL)
        check_expr(g, *superclass, ctx);
      bool hasSuperclass = *superclass != NULL;
      StmtList *methodList = *methods;
      for (isize i = 0; i < methodList->len; i++) {
        Stmt *methodStmt = methodList->data[i];
        match(*methodStmt) {
          of(Function, methodName, params, body) {
            (void)params;
            bool isInit = methodName->length == 4 &&
                          memcmp(methodName->start, "init", 4) == 0;
            CheckCtx mctx = {true, true, hasSuperclass, isInit};
            StmtList *fnBody = *body;
            for (isize j = 0; j < fnBody->len; j++)
              check_stmt(g, fnBody->data[j], mctx);
          }
          otherwise {}
        }
      }
    }
    of(Expression, expression) { check_expr(g, *expression, ctx); }
    of(Function, name, params, body) {
      (void)name;
      (void)params;
      CheckCtx fctx = {true, ctx.inClass, ctx.hasSuperclass, false};
      StmtList *fnBody = *body;
      for (isize i = 0; i < fnBody->len; i++)
        check_stmt(g, fnBody->data[i], fctx);
    }
    of(If, condition, thenBranch, elseBranch) {
      check_expr(g, *condition, ctx);
      check_stmt(g, *thenBranch, ctx);
      if (*elseBranch != NULL)
        check_stmt(g, *elseBranch, ctx);
    }
    of(Print, expression) { check_expr(g, *expression, ctx); }
    of(Return, keyword, value) {
      if (!ctx.inFun) {
        cgen_error_at(g, keyword, "Can't return from top-level code.");
      } else if (ctx.inInitializer && *value != NULL) {
        cgen_error_at(g, keyword, "Can't return a value from an initializer.");
      }
      if (*value != NULL)
        check_expr(g, *value, ctx);
    }
    of(Var, name, initializer) {
      (void)name;
      if (*initializer != NULL)
        check_expr(g, *initializer, ctx);
    }
    of(While, condition, body, end, headerEnd, hadCondition, hadIncrement) {
      (void)end;
      (void)headerEnd;
      (void)hadCondition;
      (void)hadIncrement;
      check_expr(g, *condition, ctx);
      check_stmt(g, *body, ctx);
    }
  }
}

// ---- Pass 2: resolve-scopes (L_core -> L_res) ----

typedef struct {
  const char *start;
  int length;
  int uid;
} CgenBinding;

typedef Slice(CgenBinding) CgenBindingList;

typedef struct CgenScope {
  CgenBindingList *bindings;
  struct CgenScope *parent;
  int funcId;
  bool isScriptDirect;
  int localSlots;
} CgenScope;

static CgenScope *new_scope(CGen *g, CgenScope *parent, int funcId) {
  CgenScope *scope = New(g->arena, CgenScope, 1);
  scope->bindings = New(g->arena, CgenBindingList, 1);
  scope->parent = parent;
  scope->funcId = funcId;
  scope->isScriptDirect = false;
  scope->localSlots = 0;
  return scope;
}

// Pre-pass: count declarations that will each consume exactly one uid
// (Var decls, Function decls, params) plus variable references (each a use
// record). Lets the driver Reserve the uid/use tables exactly, so their
// backing never relocates: without this, interleaved node allocations force
// every geometric regrowth to orphan its backing (~2x garbage on big files).
typedef struct {
  isize decls;
  isize refs;
} UidCounts;

static void count_expr_uids(UidCounts *c, Expr *e) {
  match(*e) {
    of(Literal, token, value) {
      (void)token;
      (void)value;
    }
    of(Assign, name, val) {
      (void)name;
      c->refs++;
      count_expr_uids(c, *val);
    }
    of(Binary, left, op, right) {
      (void)op;
      count_expr_uids(c, *left);
      count_expr_uids(c, *right);
    }
    of(Call, callee, paren, args) {
      (void)paren;
      count_expr_uids(c, *callee);
      ExprList *callArgs = *args;
      for (isize i = 0; i < callArgs->len; i++)
        count_expr_uids(c, callArgs->data[i]);
    }
    of(Get, object, name) {
      (void)name;
      count_expr_uids(c, *object);
    }
    of(Grouping, inner) { count_expr_uids(c, *inner); }
    of(Logical, left, op, right) {
      (void)op;
      count_expr_uids(c, *left);
      count_expr_uids(c, *right);
    }
    of(Set, object, name, value, endLine) {
      (void)name;
      (void)endLine;
      count_expr_uids(c, *object);
      count_expr_uids(c, *value);
    }
    of(Super, keyword, method) {
      (void)keyword;
      (void)method;
      c->refs += 2; // both synthetic `this` and `super` bindings
    }
    of(This, keyword) {
      (void)keyword;
      c->refs++;
    }
    of(Unary, op, right) {
      (void)op;
      count_expr_uids(c, *right);
    }
    of(Variable, name) {
      (void)name;
      c->refs++;
    }
  }
}

static void count_stmt_uids(UidCounts *c, Stmt *s) {
  match(*s) {
    of(Block, statements) {
      StmtList *body = *statements;
      for (isize i = 0; i < body->len; i++)
        count_stmt_uids(c, body->data[i]);
    }
    of(Class, name, superclass, methods) {
      (void)name;
      c->decls++; // the class name itself
      if (*superclass != NULL) {
        c->decls++; // synthetic `super` binding
        count_expr_uids(c, *superclass);
      }
      StmtList *methodList = *methods;
      for (isize i = 0; i < methodList->len; i++) {
        Stmt *methodStmt = methodList->data[i];
        match(*methodStmt) {
          of(Function, methodName, params, body) {
            (void)methodName;
            c->decls++; // synthetic `this` binding
            TokenList *paramList = *params;
            c->decls += paramList->len;
            StmtList *fnBody = *body;
            for (isize j = 0; j < fnBody->len; j++)
              count_stmt_uids(c, fnBody->data[j]);
          }
          otherwise {}
        }
      }
    }
    of(Expression, expression) { count_expr_uids(c, *expression); }
    of(Function, name, params, body) {
      (void)name;
      c->decls++; // the function name itself
      TokenList *paramList = *params;
      c->decls += paramList->len;
      StmtList *fnBody = *body;
      for (isize i = 0; i < fnBody->len; i++)
        count_stmt_uids(c, fnBody->data[i]);
    }
    of(If, condition, thenBranch, elseBranch) {
      count_expr_uids(c, *condition);
      count_stmt_uids(c, *thenBranch);
      if (*elseBranch != NULL)
        count_stmt_uids(c, *elseBranch);
    }
    of(Print, expression) { count_expr_uids(c, *expression); }
    of(Return, keyword, value) {
      (void)keyword;
      if (*value != NULL)
        count_expr_uids(c, *value);
    }
    of(Var, name, initializer) {
      (void)name;
      c->decls++;
      if (*initializer != NULL)
        count_expr_uids(c, *initializer);
    }
    of(While, condition, body, end, headerEnd, hadCondition, hadIncrement) {
      (void)end;
      (void)headerEnd;
      (void)hadCondition;
      (void)hadIncrement;
      count_expr_uids(c, *condition);
      count_stmt_uids(c, *body);
    }
  }
}

// Bind a name in this scope, allocating a uid. A duplicate in the same
// LOCAL scope is a compile error (mirror declareVariable); the script scope
// allows redefinition (global semantics). Returns the uid, or -1 on error.
static int scope_bind(CGen *g, CgenScope *scope, Token name) {
  // Script globals are one slot per name: redefinitions and predeclarations
  // reuse the existing uid. Local duplicate declarations are an error.
  for (isize i = 0; i < scope->bindings->len; i++) {
    CgenBinding *b = &scope->bindings->data[i];
    if (b->length == name.length &&
        memcmp(b->start, name.start, (size_t)name.length) == 0) {
      if (!scope->isScriptDirect) {
        cgen_error_at(g, &name,
                      "Already a variable with this name in this scope.");
        return -1;
      }
      return b->uid;
    }
  }
  if (!scope->isScriptDirect) {
    int *locals = &g->localCounts->data[scope->funcId];
    if (*locals >= 256) {
      cgen_error_at(g, &name, "Too many local variables in function.");
      return -1;
    }
    (*locals)++;
    scope->localSlots++;
  }
  int uid = new_uid(g, scope->funcId, name, scope->isScriptDirect);
  CgenBinding binding = {name.start, name.length, uid};
  *Push(g->arena, scope->bindings) = binding;
  return uid;
}

// Reuse the uid when this exact declaration node was pre-bound (top-level
// function hoisting); otherwise bind fresh.
static int scope_reuse_or_bind(CGen *g, CgenScope *scope, Token name) {
  for (isize i = 0; i < scope->bindings->len; i++) {
    CgenBinding *b = &scope->bindings->data[i];
    if (b->start == name.start && b->length == name.length)
      return b->uid;
  }
  return scope_bind(g, scope, name);
}

static bool scope_lookup(CGen *g, CgenScope *scope, Token name, int *outUid,
                         int *outFunc) {
  (void)g;
  for (CgenScope *s = scope; s != NULL; s = s->parent) {
    // Backwards: a later declaration in the same scope shadows earlier ones,
    // matching global redefinition semantics.
    for (isize i = s->bindings->len - 1; i >= 0; i--) {
      CgenBinding *b = &s->bindings->data[i];
      if (b->length == name.length &&
          memcmp(b->start, name.start, (size_t)name.length) == 0) {
        *outUid = b->uid;
        *outFunc = s->funcId;
        return true;
      }
    }
  }
  return false;
}

// Record a use of uid from function userFunc for capture analysis: a
// non-global uid used outside its declaring function must live in a heap
// cell shared with nested closures.
static void record_use(CGen *g, int uid, int declFunc, int userFunc) {
  *Push(g->arena, g->useUid) = uid;
  *Push(g->arena, g->useFunc) = userFunc;
  if (uid > 0 && declFunc != userFunc && !uid_is_global(g, uid)) {
    g->uidCaptured->data[uid - 1] = true;
  }
}

static Token synthetic_token(const char *text, int length, int line) {
  Token tok;
  tok.type = TOKEN_IDENTIFIER;
  tok.start = text;
  tok.length = length;
  tok.line = line;
  return tok;
}

static RExpr *resolve_expr(CGen *g, CgenScope *scope, Expr *e);

static RExprList *resolve_args(CGen *g, CgenScope *scope, ExprList *args) {
  RExprList *rargs = New(g->arena, RExprList, 1);
  for (isize i = 0; i < args->len; i++) {
    RExpr *a = resolve_expr(g, scope, args->data[i]);
    if (g->hadError)
      return NULL;
    *Push(g->arena, rargs) = a;
  }
  return rargs;
}

// Validate a use of `super`, mirroring clox's super_() context checks.
static bool resolve_super_context(CGen *g, Token keyword, int *outThis,
                                  int *outSuper) {
  *outThis = -1;
  *outSuper = -1;
  if (g->currentClass == NULL) {
    cgen_error_at(g, &keyword, "Can't use 'super' outside of a class.");
    return false;
  }
  if (!g->currentClass->hasSuperclass) {
    cgen_error_at(g, &keyword,
                  "Can't use 'super' in a class with no superclass.");
    return false;
  }
  *outThis = g->currentClass->thisUid;
  *outSuper = g->currentClass->superUid;
  return true;
}

// clox's namedVariable(syntheticToken("this"/"super")): upvalue-limit
// effects happen at the method name token (parser.previous after the
// identifier consume), and the reference is recorded for capture.
static void resolve_synthetic_use(CGen *g, CgenScope *scope, int uid,
                                  Token *token) {
  check_variable_reference(g, uid, uid_func(g, uid), scope->funcId, token);
  if (g->hadError)
    return;
  record_use(g, uid, uid_func(g, uid), scope->funcId);
}

static RExpr *resolve_expr(CGen *g, CgenScope *scope, Expr *e);
static RStmt *resolve_stmt(CGen *g, CgenScope *scope, Stmt *s);
static void resolve_list(CGen *g, CgenScope *scope, StmtList *stmts,
                         RStmtList *out);

static RExpr *resolve_expr(CGen *g, CgenScope *scope, Expr *e) {
  if (g->hadError)
    return NULL;
  match(*e) {
    of(Literal, token, value) {
      if (IS_NUMBER(*value) || IS_STRING(*value))
        add_constant(g, scope->funcId, *token);
      if (g->hadError)
        return NULL;
      return newRExpr(g, RLiteral(*value));
    }
    of(Assign, name, val) {
      // Unresolvable targets lower to a runtime abort (parity with the
      // VM's OP_SET_GLOBAL failure); the value still evaluates first.
      int uid = -1, declFunc = -1;
      scope_lookup(g, scope, *name, &uid, &declFunc);
      check_variable_reference(g, uid, declFunc, scope->funcId, name);
      if (g->hadError)
        return NULL;
      RExpr *value = resolve_expr(g, scope, *val);
      if (g->hadError)
        return NULL;
      if (uid >= 0)
        record_use(g, uid, declFunc, scope->funcId);
      return newRExpr(g, RAssign(*name, uid, value));
    }
    of(Binary, left, op, right) {
      RExpr *l = resolve_expr(g, scope, *left);
      if (g->hadError)
        return NULL;
      RExpr *r = resolve_expr(g, scope, *right);
      if (g->hadError)
        return NULL;
      return newRExpr(g, RBinary(l, *op, r));
    }
    of(Call, callee, paren, args) {
      ExprList *callArgs = *args;
      Expr *calleeExpr = *callee;
      match(*calleeExpr) {
        of(Get, object, name) {
          RExpr *obj = resolve_expr(g, scope, *object);
          if (g->hadError)
            return NULL;
          // clox dot(): property/invoke name constant before arguments.
          add_constant(g, scope->funcId, *name);
          if (g->hadError)
            return NULL;
          RExprList *rargs = resolve_args(g, scope, callArgs);
          if (g->hadError)
            return NULL;
          return newRExpr(g, RInvoke(obj, *name, *paren, rargs));
        }
        of(Super, keyword, method) {
          int thisUid, superUid;
          if (!resolve_super_context(g, *keyword, &thisUid, &superUid))
            return NULL;
          add_constant(g, scope->funcId, *method);
          if (g->hadError)
            return NULL;
          // clox resolves `this` before the argument list and `super` after.
          resolve_synthetic_use(g, scope, thisUid, method);
          if (g->hadError)
            return NULL;
          RExprList *rargs = resolve_args(g, scope, callArgs);
          if (g->hadError)
            return NULL;
          resolve_synthetic_use(g, scope, superUid, method);
          if (g->hadError)
            return NULL;
          return newRExpr(g, RSuperInvoke(*keyword, *method, *paren, thisUid,
                                          superUid, rargs));
        }
        otherwise {
          RExpr *c = resolve_expr(g, scope, calleeExpr);
          if (g->hadError)
            return NULL;
          RExprList *rargs = resolve_args(g, scope, callArgs);
          if (g->hadError)
            return NULL;
          return newRExpr(g, RCall(c, *paren, rargs));
        }
      }
    }
    of(Get, object, name) {
      RExpr *obj = resolve_expr(g, scope, *object);
      if (g->hadError)
        return NULL;
      add_constant(g, scope->funcId, *name);
      if (g->hadError)
        return NULL;
      return newRExpr(g, RGet(obj, *name));
    }
    of(Grouping, inner) {
      RExpr *x = resolve_expr(g, scope, *inner);
      if (g->hadError)
        return NULL;
      return newRExpr(g, RGrouping(x));
    }
    of(Logical, left, op, right) {
      RExpr *l = resolve_expr(g, scope, *left);
      if (g->hadError)
        return NULL;
      RExpr *r = resolve_expr(g, scope, *right);
      if (g->hadError)
        return NULL;
      return newRExpr(g, RLogical(l, *op, r));
    }
    of(Set, object, name, value, endLine) {
      RExpr *obj = resolve_expr(g, scope, *object);
      if (g->hadError)
        return NULL;
      // clox dot(): field-name constant before the assignment RHS.
      add_constant(g, scope->funcId, *name);
      if (g->hadError)
        return NULL;
      RExpr *val = resolve_expr(g, scope, *value);
      if (g->hadError)
        return NULL;
      return newRExpr(g, RSet(obj, *name, val, *endLine));
    }
    of(Super, keyword, method) {
      int thisUid, superUid;
      if (!resolve_super_context(g, *keyword, &thisUid, &superUid))
        return NULL;
      add_constant(g, scope->funcId, *method);
      if (g->hadError)
        return NULL;
      resolve_synthetic_use(g, scope, thisUid, method);
      if (g->hadError)
        return NULL;
      resolve_synthetic_use(g, scope, superUid, method);
      if (g->hadError)
        return NULL;
      return newRExpr(g, RSuper(*keyword, *method, thisUid, superUid));
    }
    of(This, keyword) {
      if (g->currentClass == NULL) {
        cgen_error_at(g, keyword, "Can't use 'this' outside of a class.");
        return NULL;
      }
      int uid = g->currentClass->thisUid;
      check_variable_reference(g, uid, uid_func(g, uid), scope->funcId,
                               keyword);
      if (g->hadError)
        return NULL;
      record_use(g, uid, uid_func(g, uid), scope->funcId);
      return newRExpr(g, RVar(*keyword, uid));
    }
    of(Unary, op, right) {
      RExpr *x = resolve_expr(g, scope, *right);
      if (g->hadError)
        return NULL;
      return newRExpr(g, RUnary(*op, x));
    }
    of(Variable, name) {
      // Unresolvable names lower to a runtime abort, matching the VM's
      // OP_GET_GLOBAL failure (message + exit 70), even when unreachable.
      int uid = -1, declFunc = -1;
      scope_lookup(g, scope, *name, &uid, &declFunc);
      check_variable_reference(g, uid, declFunc, scope->funcId, name);
      if (g->hadError)
        return NULL;
      if (uid >= 0)
        record_use(g, uid, declFunc, scope->funcId);
      return newRExpr(g, RVar(*name, uid));
    }
  }
  return NULL; /* unreachable */
}

static RStmt *resolve_branch(CGen *g, CgenScope *scope, Stmt *s) {
  return resolve_stmt(g, new_scope(g, scope, scope->funcId), s);
}

// Scan a resolved initializer for a use of the variable being declared
// (the VM errors on reading a local in its own initializer).
static bool init_uses_uid(CGen *g, RExpr *e, int uid) {
  (void)g;
  match(*e) {
    of(RLiteral, value) {
      (void)value;
      return false;
    }
    of(RVar, token, use) {
      (void)token;
      return *use == uid;
    }
    of(RAssign, token, use, value) {
      (void)token;
      if (*use == uid)
        return true;
      return init_uses_uid(g, *value, uid);
    }
    of(RBinary, left, op, right) {
      (void)op;
      return init_uses_uid(g, *left, uid) || init_uses_uid(g, *right, uid);
    }
    of(RGrouping, inner) { return init_uses_uid(g, *inner, uid); }
    of(RLogical, left, op, right) {
      (void)op;
      return init_uses_uid(g, *left, uid) || init_uses_uid(g, *right, uid);
    }
    of(RUnary, op, right) {
      (void)op;
      return init_uses_uid(g, *right, uid);
    }
    of(RCall, callee, paren, args) {
      (void)paren;
      RExprList *callArgs = *args;
      if (init_uses_uid(g, *callee, uid))
        return true;
      for (isize i = 0; i < callArgs->len; i++) {
        if (init_uses_uid(g, callArgs->data[i], uid))
          return true;
      }
      return false;
    }
    of(RGet, object, name) {
      (void)name;
      return init_uses_uid(g, *object, uid);
    }
    of(RSet, object, name, value, endLine) {
      (void)name;
      (void)endLine;
      return init_uses_uid(g, *object, uid) || init_uses_uid(g, *value, uid);
    }
    of(RInvoke, object, name, paren, args) {
      (void)name;
      (void)paren;
      if (init_uses_uid(g, *object, uid))
        return true;
      RExprList *callArgs = *args;
      for (isize i = 0; i < callArgs->len; i++) {
        if (init_uses_uid(g, callArgs->data[i], uid))
          return true;
      }
      return false;
    }
    of(RSuper, keyword, method, thisUid, superUid) {
      (void)keyword;
      (void)method;
      (void)thisUid;
      (void)superUid;
      return false;
    }
    of(RSuperInvoke, keyword, method, paren, thisUid, superUid, args) {
      (void)keyword;
      (void)method;
      (void)paren;
      (void)thisUid;
      (void)superUid;
      RExprList *callArgs = *args;
      for (isize i = 0; i < callArgs->len; i++) {
        if (init_uses_uid(g, callArgs->data[i], uid))
          return true;
      }
      return false;
    }
  }
  return false;
}

// Bytecode-size model of the clox emitter, used only for the 16-bit loop
// offset limit (`Loop body too large.`). Counts bytes the VM's compiler
// would emit for the resolved AST, so the same bodies cross UINT16_MAX.
static int64_t r_expr_bytecode_size(CGen *g, RExpr *e);

static int64_t r_expr_list_bytecode_size(CGen *g, RExprList *list) {
  int64_t n = 0;
  for (isize i = 0; i < list->len; i++)
    n += r_expr_bytecode_size(g, list->data[i]);
  return n;
}

static int64_t r_expr_bytecode_size(CGen *g, RExpr *e) {
  match(*e) {
    of(RLiteral, value) {
      Value v = *value;
      return (IS_NUMBER(v) || IS_STRING(v)) ? 2 : 1;
    }
    of(RVar, token, uid) {
      (void)token;
      (void)uid;
      return 2;
    }
    of(RAssign, token, uid, value) {
      (void)token;
      (void)uid;
      return 2 + r_expr_bytecode_size(g, *value);
    }
    of(RBinary, left, op, right) {
      int64_t opBytes =
          (op->type == TOKEN_BANG_EQUAL || op->type == TOKEN_GREATER_EQUAL ||
           op->type == TOKEN_LESS_EQUAL)
              ? 2
              : 1;
      return r_expr_bytecode_size(g, *left) + opBytes +
             r_expr_bytecode_size(g, *right);
    }
    of(RGrouping, inner) { return r_expr_bytecode_size(g, *inner); }
    of(RLogical, left, op, right) {
      int64_t opBytes = op->type == TOKEN_AND ? 4 : 7;
      return r_expr_bytecode_size(g, *left) + opBytes +
             r_expr_bytecode_size(g, *right);
    }
    of(RUnary, op, right) {
      (void)op;
      return 1 + r_expr_bytecode_size(g, *right);
    }
    of(RCall, callee, paren, args) {
      (void)paren;
      return r_expr_bytecode_size(g, *callee) +
             r_expr_list_bytecode_size(g, *args) + 2;
    }
    of(RGet, object, name) {
      (void)name;
      return r_expr_bytecode_size(g, *object) + 2;
    }
    of(RSet, object, name, value, endLine) {
      (void)name;
      (void)endLine;
      return r_expr_bytecode_size(g, *object) +
             r_expr_bytecode_size(g, *value) + 2;
    }
    of(RInvoke, object, name, paren, args) {
      (void)name;
      (void)paren;
      return r_expr_bytecode_size(g, *object) +
             r_expr_list_bytecode_size(g, *args) + 3;
    }
    of(RSuper, keyword, method, thisUid, superUid) {
      (void)keyword;
      (void)method;
      (void)thisUid;
      (void)superUid;
      return 6;
    }
    of(RSuperInvoke, keyword, method, paren, thisUid, superUid, args) {
      (void)keyword;
      (void)method;
      (void)paren;
      (void)thisUid;
      (void)superUid;
      return r_expr_list_bytecode_size(g, *args) + 7;
    }
  }
  return 0;
}

static int64_t r_stmt_bytecode_size(CGen *g, RStmt *s) {
  match(*s) {
    of(RBlock, statements) {
      RStmtList *body = *statements;
      int64_t n = 0;
      for (isize i = 0; i < body->len; i++)
        n += r_stmt_bytecode_size(g, body->data[i]);
      // endScope pops every local declared directly in this block.
      for (isize i = 0; i < body->len; i++) {
        match(*body->data[i]) {
          of(RVarDecl, token, uid, initializer) {
            (void)token;
            (void)initializer;
            if (!uid_is_global(g, *uid))
              n++;
          }
          of(RFunDecl, token, uid, funcId, params, body) {
            (void)token;
            (void)funcId;
            (void)params;
            (void)body;
            if (!uid_is_global(g, *uid))
              n++;
          }
          of(RClass, name, superExpr, superToken, methods, uid, superUid) {
            (void)name;
            (void)superExpr;
            (void)superToken;
            (void)superUid;
            (void)methods;
            if (!uid_is_global(g, *uid))
              n++;
          }
          otherwise {}
        }
      }
      return n;
    }
    of(RClass, name, superExpr, superToken, methods, uid, superUid) {
      (void)name;
      (void)superToken;
      (void)superUid;
      int64_t n = 2; // OP_CLASS
      if (uid_is_global(g, *uid))
        n += 2; // OP_DEFINE_GLOBAL
      if (*superExpr != NULL) {
        n += r_expr_bytecode_size(g, *superExpr);
        n += 2; // namedVariable(className) before OP_INHERIT
        n += 1; // OP_INHERIT
        n += 1; // endScope pops the synthetic `super` local
      }
      n += 2; // namedVariable(className) before the class body
      CgenMethodList *methodList = *methods;
      for (isize i = 0; i < methodList->len; i++) {
        CgenMethod *m = &methodList->data[i];
        n += 4 + 2 * upvalue_count(g, m->funcId); // closure + upvalues + method
      }
      n += 1; // OP_POP after the class body
      return n;
    }
    of(RExpression, expression) {
      return r_expr_bytecode_size(g, *expression) + 1;
    }
    of(RFunDecl, name, uid, funcId, params, body) {
      (void)name;
      (void)params;
      (void)body;
      int64_t n = 2 + 2 * upvalue_count(g, *funcId);
      if (uid_is_global(g, *uid))
        n += 2; // OP_DEFINE_GLOBAL
      return n;
    }
    of(RIf, condition, thenBranch, elseBranch) {
      int64_t n = r_expr_bytecode_size(g, *condition) + 8 +
                  r_stmt_bytecode_size(g, *thenBranch);
      if (*elseBranch != NULL)
        n += r_stmt_bytecode_size(g, *elseBranch);
      return n;
    }
    of(RPrint, expression) {
      return r_expr_bytecode_size(g, *expression) + 1;
    }
    of(RReturn, keyword, value) {
      (void)keyword;
      if (*value == NULL)
        return 2;
      return r_expr_bytecode_size(g, *value) + 1;
    }
    of(RVarDecl, token, uid, initializer) {
      (void)token;
      int64_t n = *initializer != NULL
                      ? r_expr_bytecode_size(g, *initializer)
                      : 1;
      if (uid_is_global(g, *uid))
        n += 2; // OP_DEFINE_GLOBAL
      return n;
    }
    of(RWhile, condition, body, pre) {
      (void)pre;
      return r_expr_bytecode_size(g, *condition) +
             r_stmt_bytecode_size(g, *body) + 8;
    }
  }
  return 0;
}

// Match clox's two bytecode limits: emitLoop() ("Loop body too large.") and
// patchJump() ("Too much code to jump over."), including for-loop lowering.
static bool check_loop_limits(CGen *g, RExpr *cond, RStmt *body, Token *end,
                              Token *headerEnd, bool hadCondition,
                              bool hadIncrement) {
  int64_t condBlock = hadCondition ? r_expr_bytecode_size(g, cond) + 4 : 0;
  int64_t total = r_stmt_bytecode_size(g, body);
  int64_t bodyBytes = total;
  int64_t incBytes = 0;
  if (hadIncrement) {
    match(*body) {
      of(RBlock, statements) {
        RStmtList *list = *statements;
        if (list->len > 0) {
          match(*list->data[list->len - 1]) {
            of(RExpression, expression) {
              incBytes = r_expr_bytecode_size(g, *expression);
              bodyBytes = total - (incBytes + 1);
            }
            otherwise {}
          }
        }
      }
      otherwise {}
    }
    if (condBlock + incBytes + 7 > 65535) {
      cgen_error_at(g, headerEnd, "Loop body too large.");
      return false;
    }
    if (incBytes + 4 > 65535) {
      cgen_error_at(g, headerEnd, "Too much code to jump over.");
      return false;
    }
    if (incBytes + bodyBytes + 7 > 65535) {
      cgen_error_at(g, end, "Loop body too large.");
      return false;
    }
    if (hadCondition && incBytes + bodyBytes + 11 > 65535) {
      cgen_error_at(g, end, "Too much code to jump over.");
      return false;
    }
  } else if (hadCondition) {
    if (condBlock + bodyBytes + 3 > 65535) {
      cgen_error_at(g, end, "Loop body too large.");
      return false;
    }
    if (bodyBytes + 4 > 65535) {
      cgen_error_at(g, end, "Too much code to jump over.");
      return false;
    }
  } else if (bodyBytes + 3 > 65535) {
    cgen_error_at(g, end, "Loop body too large.");
    return false;
  }
  return true;
}

static RStmt *resolve_stmt(CGen *g, CgenScope *scope, Stmt *s) {
  if (g->hadError)
    return NULL;
  match(*s) {
    of(Block, statements) {
      CgenScope *bs = new_scope(g, scope, scope->funcId);
      RStmtList *body = New(g->arena, RStmtList, 1);
      resolve_list(g, bs, *statements, body);
      if (g->hadError)
        return NULL;
      if (bs->localSlots > 0)
        g->localCounts->data[bs->funcId] -= bs->localSlots;
      return newRStmt(g, RBlock(body));
    }
    of(Class, name, superclass, methods) {
      // clox identifierConstant(className) before declareVariable().
      add_constant(g, scope->funcId, *name);
      if (g->hadError)
        return NULL;
      int uid = scope_reuse_or_bind(g, scope, *name);
      if (g->hadError)
        return NULL;
      if (uid == g->clockUid)
        g->clockDeclared = true;
      bool isGlobal = uid_is_global(g, uid);

      RExpr *superExpr = NULL;
      Token superToken = {0};
      int superUid = 0;
      bool hasSuper = *superclass != NULL;
      if (hasSuper) {
        Expr *sup = *superclass;
        match(*sup) {
          of(Variable, superName) { superToken = *superName; }
          otherwise { superToken = *name; }
        }
        superExpr = resolve_expr(g, scope, sup);
        if (g->hadError)
          return NULL;
        // clox beginScope/addLocal("super"), then namedVariable(className).
        int *locals = &g->localCounts->data[scope->funcId];
        if (*locals >= 256) {
          cgen_error_at(g, &superToken,
                        "Too many local variables in function.");
          return NULL;
        }
        (*locals)++;
        if (isGlobal) {
          add_constant(g, scope->funcId, *name);
          if (g->hadError)
            return NULL;
        }
        Token synSuper = synthetic_token("super", 5, superToken.line);
        superUid = new_uid(g, scope->funcId, synSuper, false);
      }

      // namedVariable(className) to load the class before its body.
      if (isGlobal) {
        add_constant(g, scope->funcId, *name);
        if (g->hadError)
          return NULL;
      }

      StmtList *methodList = *methods;
      CgenMethodList *rmethods = New(g->arena, CgenMethodList, 1);
      Reserve(g->arena, rmethods, methodList->len);
      for (isize i = 0; i < methodList->len; i++) {
        Stmt *methodStmt = methodList->data[i];
        match(*methodStmt) {
          of(Function, mname, params, body) {
            // clox method(): method name constant, then the closure.
            add_constant(g, scope->funcId, *mname);
            if (g->hadError)
              return NULL;
            int fid = begin_function(g, scope->funcId);
            Token thisTok = synthetic_token("this", 4, mname->line);
            int thisUid = new_uid(g, fid, thisTok, false);

            CgenClassCtx *cctx = New(g->arena, CgenClassCtx, 1);
            cctx->hasSuperclass = hasSuper;
            cctx->thisUid = thisUid;
            cctx->superUid = superUid;
            cctx->enclosing = g->currentClass;
            CgenClassCtx *savedClass = g->currentClass;
            g->currentClass = cctx;

            CgenScope *fscope = new_scope(g, scope, fid);
            TokenList *paramList = *params;
            CgenParamList *rparams = New(g->arena, CgenParamList, 1);
            for (isize j = 0; j < paramList->len; j++) {
              int puid = scope_bind(g, fscope, paramList->data[j]);
              if (g->hadError) {
                g->currentClass = savedClass;
                return NULL;
              }
              CgenParam p = {paramList->data[j], puid};
              *Push(g->arena, rparams) = p;
            }
            RStmtList *rbody = New(g->arena, RStmtList, 1);
            resolve_list(g, fscope, *body, rbody);
            g->currentClass = savedClass;
            if (g->hadError)
              return NULL;

            // function() emits OP_CLOSURE with the method object constant
            // into the enclosing chunk after compiling the body.
            add_constant(g, scope->funcId, *mname);
            if (g->hadError)
              return NULL;

            bool isInit =
                mname->length == 4 && memcmp(mname->start, "init", 4) == 0;
            CgenMethod m = {*mname, fid, thisUid, isInit, rparams, rbody};
            *Push(g->arena, rmethods) = m;
          }
          otherwise {}
        }
      }
      if (hasSuper)
        g->localCounts->data[scope->funcId]--;
      return newRStmt(
          g, RClass(*name, superExpr, superToken, rmethods, uid, superUid));
    }
    of(Expression, expression) {
      RExpr *x = resolve_expr(g, scope, *expression);
      if (g->hadError)
        return NULL;
      return newRStmt(g, RExpression(x));
    }
    of(Function, name, params, body) {
      // Bound in the enclosing scope before resolving the body so the
      // function can recurse. Top-level names may already be pre-bound.
      int uid = scope_reuse_or_bind(g, scope, *name);
      if (g->hadError)
        return NULL;
      if (uid_is_global(g, uid)) {
        // clox parseVariable global name constant before compiling body.
        add_constant(g, scope->funcId, *name);
        if (g->hadError)
          return NULL;
      }
      int fid = begin_function(g, scope->funcId);
      CgenScope *fscope = new_scope(g, scope, fid);
      TokenList *paramList = *params;
      CgenParamList *rparams = New(g->arena, CgenParamList, 1);
      for (isize i = 0; i < paramList->len; i++) {
        int puid = scope_bind(g, fscope, paramList->data[i]);
        if (g->hadError)
          return NULL;
        CgenParam p = {paramList->data[i], puid};
        *Push(g->arena, rparams) = p;
      }
      RStmtList *rbody = New(g->arena, RStmtList, 1);
      resolve_list(g, fscope, *body, rbody);
      if (g->hadError)
        return NULL;
      // function() emits OP_CLOSURE with the function object constant into
      // the enclosing chunk after compiling its body.
      add_constant(g, scope->funcId, *name);
      if (g->hadError)
        return NULL;
      return newRStmt(g, RFunDecl(*name, uid, fid, rparams, rbody));
    }
    of(If, condition, thenBranch, elseBranch) {
      RExpr *cond = resolve_expr(g, scope, *condition);
      if (g->hadError)
        return NULL;
      RStmt *thenB = resolve_branch(g, scope, *thenBranch);
      if (g->hadError)
        return NULL;
      RStmt *elseB = NULL;
      if (*elseBranch != NULL) {
        elseB = resolve_branch(g, scope, *elseBranch);
        if (g->hadError)
          return NULL;
      }
      return newRStmt(g, RIf(cond, thenB, elseB));
    }
    of(Print, expression) {
      RExpr *x = resolve_expr(g, scope, *expression);
      if (g->hadError)
        return NULL;
      return newRStmt(g, RPrint(x));
    }
    of(Return, keyword, value) {
      RExpr *v = NULL;
      if (*value != NULL) {
        v = resolve_expr(g, scope, *value);
        if (g->hadError)
          return NULL;
      }
      return newRStmt(g, RReturn(*keyword, v));
    }
    of(Var, name, initializer) {
      if (scope->isScriptDirect) {
        // clox parseVariable: global name constant precedes the initializer.
        add_constant(g, scope->funcId, *name);
        if (g->hadError)
          return NULL;
        // Initializer resolves in the ENCLOSING scope: it cannot see its
        // own var (script scope has no locals; a same-name global read is
        // legal and resolves to the earlier binding).
        RExpr *init = NULL;
        if (*initializer != NULL) {
          init = resolve_expr(g, scope, *initializer);
          if (g->hadError)
            return NULL;
        }
        int uid = scope_bind(g, scope, *name);
        if (g->hadError)
          return NULL;
        return newRStmt(g, RVarDecl(*name, uid, init));
      }
      // Local scope: bind first (mirror declareVariable), so the
      // initializer sees the variable itself as uninitialized...
      int uid = scope_bind(g, scope, *name);
      if (g->hadError)
        return NULL;
      RExpr *init = NULL;
      if (*initializer != NULL) {
        init = resolve_expr(g, scope, *initializer);
        if (g->hadError)
          return NULL;
        if (init_uses_uid(g, init, uid)) {
          cgen_error_at(g, name,
                        "Can't read local variable in its own initializer.");
          return NULL;
        }
      }
      return newRStmt(g, RVarDecl(*name, uid, init));
    }
    of(While, condition, body, end, headerEnd, hadCondition, hadIncrement) {
      RExpr *cond = resolve_expr(g, scope, *condition);
      if (g->hadError)
        return NULL;
      RStmt *b = resolve_branch(g, scope, *body);
      if (g->hadError)
        return NULL;
      if (!check_loop_limits(g, cond, b, end, headerEnd, *hadCondition,
                             *hadIncrement))
        return NULL;
      RStmtList *pre = New(g->arena, RStmtList, 1);
      return newRStmt(g, RWhile(cond, b, pre));
    }
  }
  return NULL; /* unreachable */
}

static void resolve_list(CGen *g, CgenScope *scope, StmtList *stmts,
                         RStmtList *out) {
  // Slice pattern: exact Reserve up front keeps the backing at the arena tip
  // (in-place growth, nothing orphaned). Without it, node allocations between
  // pushes force every geometric regrowth to relocate and abandon the old
  // backing, pinning ~2x garbage until the arena is released.
  Reserve(g->arena, out, out->len + stmts->len);
  for (isize i = 0; i < stmts->len; i++) {
    RStmt *s = resolve_stmt(g, scope, stmts->data[i]);
    if (g->hadError)
      return;
    *Push(g->arena, out) = s;
  }
}

// ---- Pass 3: lower-logical (L_res -> L_flat) ----

typedef struct {
  RStmtList *pre;
  RExpr *expr;
} LoweredExpr;

static Token tmp_token(int line) {
  Token tok;
  tok.type = TOKEN_IDENTIFIER;
  tok.start = "$t";
  tok.length = 2;
  tok.line = line;
  return tok;
}

static Token bang_token(int line) {
  Token tok;
  tok.type = TOKEN_BANG;
  tok.start = "!";
  tok.length = 1;
  tok.line = line;
  return tok;
}

// Append every statement in src to out.
static void append_list(CGen *g, RStmtList *out, RStmtList *src) {
  Reserve(g->arena, out, out->len + src->len);
  for (isize i = 0; i < src->len; i++)
    *Push(g->arena, out) = src->data[i];
}

static void lower_expr(CGen *g, RExpr *e, RStmtList *pre, LoweredExpr *out);

static bool expr_has_effect(CGen *g, RExpr *e) {
  (void)g;
  match(*e) {
    of(RLiteral, value) {
      (void)value;
      return false;
    }
    of(RVar, token, uid) {
      (void)token;
      (void)uid;
      return false;
    }
    of(RAssign, token, uid, value) {
      (void)token;
      (void)uid;
      (void)value;
      return true;
    }
    of(RBinary, left, op, right) {
      (void)op;
      return expr_has_effect(g, *left) || expr_has_effect(g, *right);
    }
    of(RGrouping, inner) { return expr_has_effect(g, *inner); }
    of(RLogical, left, op, right) {
      (void)left;
      (void)op;
      (void)right;
      return true;
    }
    of(RUnary, op, right) {
      (void)op;
      return expr_has_effect(g, *right);
    }
    of(RCall, callee, paren, args) {
      (void)callee;
      (void)paren;
      (void)args;
      return true;
    }
    of(RGet, object, name) {
      (void)object;
      (void)name;
      return true;
    }
    of(RSet, object, name, value, endLine) {
      (void)object;
      (void)name;
      (void)value;
      (void)endLine;
      return true;
    }
    of(RInvoke, object, name, paren, args) {
      (void)object;
      (void)name;
      (void)paren;
      (void)args;
      return true;
    }
    of(RSuper, keyword, method, thisUid, superUid) {
      (void)keyword;
      (void)method;
      (void)thisUid;
      (void)superUid;
      return true;
    }
    of(RSuperInvoke, keyword, method, paren, thisUid, superUid, args) {
      (void)keyword;
      (void)method;
      (void)paren;
      (void)thisUid;
      (void)superUid;
      (void)args;
      return true;
    }
  }
  return false;
}

// Pure expressions can still abort at runtime (undefined globals, type errors).
// C argument evaluation order is unspecified, so such operands must still be
// sequenced relative to later operands.
static bool expr_may_abort(CGen *g, RExpr *e) {
  match(*e) {
    of(RLiteral, value) {
      (void)value;
      return false;
    }
    of(RVar, token, uid) {
      (void)token;
      return *uid < 0 || uid_is_global(g, *uid);
    }
    of(RAssign, token, uid, value) {
      (void)token;
      (void)uid;
      (void)value;
      return true;
    }
    of(RBinary, left, op, right) {
      (void)left;
      (void)right;
      if (op->type == TOKEN_EQUAL_EQUAL || op->type == TOKEN_BANG_EQUAL)
        return expr_may_abort(g, *left) || expr_may_abort(g, *right);
      return true;
    }
    of(RGrouping, inner) { return expr_may_abort(g, *inner); }
    of(RLogical, left, op, right) {
      (void)left;
      (void)op;
      (void)right;
      return true;
    }
    of(RUnary, op, right) {
      if (op->type == TOKEN_MINUS)
        return true;
      return expr_may_abort(g, *right);
    }
    of(RCall, callee, paren, args) {
      (void)callee;
      (void)paren;
      (void)args;
      return true;
    }
    of(RGet, object, name) {
      (void)object;
      (void)name;
      return true;
    }
    of(RSet, object, name, value, endLine) {
      (void)object;
      (void)name;
      (void)value;
      (void)endLine;
      return true;
    }
    of(RInvoke, object, name, paren, args) {
      (void)object;
      (void)name;
      (void)paren;
      (void)args;
      return true;
    }
    of(RSuper, keyword, method, thisUid, superUid) {
      (void)keyword;
      (void)method;
      (void)thisUid;
      (void)superUid;
      return true;
    }
    of(RSuperInvoke, keyword, method, paren, thisUid, superUid, args) {
      (void)keyword;
      (void)method;
      (void)paren;
      (void)thisUid;
      (void)superUid;
      (void)args;
      return true;
    }
  }
  return true;
}

// Bind e to a fresh temp appended to pre, returning an RVar over it.
// Fixes C argument evaluation order (otherwise unspecified) to Lox
// left-to-right for effectful operands.
static RExpr *spill_to_tmp(CGen *g, RStmtList *pre, RExpr *e, int line) {
  Token tt = tmp_token(line);
  int tmp = new_uid(g, -1, tt, false);
  *Push(g->arena, pre) = newRStmt(g, RVarDecl(tt, tmp, e));
  return newRExpr(g, RVar(tt, tmp));
}

// Lower e, appending any required pre-statements to the caller-supplied list.
static void lower_expr(CGen *g, RExpr *e, RStmtList *pre, LoweredExpr *out) {
  out->pre = pre;
  out->expr = NULL;
  if (g->hadError)
    return;
  match(*e) {
    of(RLiteral, value) {
      (void)value;
      out->expr = e;
    }
    of(RVar, token, uid) {
      (void)token;
      (void)uid;
      out->expr = e;
    }
    of(RAssign, token, uid, value) {
      LoweredExpr v;
      lower_expr(g, *value, pre, &v);
      if (g->hadError)
        return;
      out->expr = newRExpr(g, RAssign(*token, *uid, v.expr));
    }
    of(RBinary, left, op, right) {
      LoweredExpr l;
      lower_expr(g, *left, pre, &l);
      if (g->hadError)
        return;
      RExpr *le = l.expr;
      bool l_spilled = false;
      if (expr_has_effect(g, le)) {
        le = spill_to_tmp(g, pre, le, op->line);
        l_spilled = true;
      }
      RStmtList *rpre = New(g->arena, RStmtList, 1);
      LoweredExpr r;
      lower_expr(g, *right, rpre, &r);
      if (g->hadError)
        return;
      if (!l_spilled &&
          (rpre->len > 0 || expr_has_effect(g, r.expr) ||
           expr_may_abort(g, r.expr))) {
        // Right has side effects/aborts or pre-statements: capture the left
        // value before those statements run.
        le = spill_to_tmp(g, pre, l.expr, op->line);
      }
      append_list(g, pre, rpre);
      RExpr *re = r.expr;
      if (expr_has_effect(g, re))
        re = spill_to_tmp(g, pre, re, op->line);
      out->expr = newRExpr(g, RBinary(le, *op, re));
    }
    of(RGrouping, inner) {
      LoweredExpr x;
      lower_expr(g, *inner, pre, &x);
      if (g->hadError)
        return;
      out->expr = newRExpr(g, RGrouping(x.expr));
    }
    of(RLogical, left, op, right) {
      int line = op->line;
      LoweredExpr l;
      lower_expr(g, *left, pre, &l);
      if (g->hadError)
        return;
      Token tt = tmp_token(line);
      int tmp = new_uid(g, -1, tt, false);
      *Push(g->arena, pre) = newRStmt(g, RVarDecl(tt, tmp, l.expr));
      RStmtList *thenBody = New(g->arena, RStmtList, 1);
      LoweredExpr r;
      lower_expr(g, *right, thenBody, &r);
      if (g->hadError)
        return;
      RExpr *tref = newRExpr(g, RVar(tt, tmp));
      // Emitter wraps conditions as `if (!is_falsey(cond))`, so `and`
      // enters on a bare (truthy) temp while `or` enters on `!temp`.
      RExpr *test = (op->type == TOKEN_AND)
                        ? tref
                        : newRExpr(g, RUnary(bang_token(line), tref));
      *Push(g->arena, thenBody) =
          newRStmt(g, RExpression(newRExpr(g, RAssign(tt, tmp, r.expr))));
      *Push(g->arena, pre) =
          newRStmt(g, RIf(test, newRStmt(g, RBlock(thenBody)), NULL));
      out->expr = newRExpr(g, RVar(tt, tmp));
    }
    of(RUnary, op, right) {
      LoweredExpr x;
      lower_expr(g, *right, pre, &x);
      if (g->hadError)
        return;
      out->expr = newRExpr(g, RUnary(*op, x.expr));
    }
    of(RCall, callee, paren, args) {
      RExprList *callArgs = *args;
      isize n = callArgs->len + 1;
      RStmtList **pres = New(g->arena, RStmtList *, n, NO_INIT);
      RExpr **exprs = New(g->arena, RExpr *, n, NO_INIT);
      pres[0] = New(g->arena, RStmtList, 1);
      LoweredExpr c;
      lower_expr(g, *callee, pres[0], &c);
      if (g->hadError)
        return;
      exprs[0] = c.expr;
      for (isize i = 0; i < callArgs->len; i++) {
        pres[i + 1] = New(g->arena, RStmtList, 1);
        LoweredExpr a;
        lower_expr(g, callArgs->data[i], pres[i + 1], &a);
        if (g->hadError)
          return;
        exprs[i + 1] = a.expr;
      }
      RExpr *ce = NULL;
      RExprList *rargs = New(g->arena, RExprList, 1);
      for (isize i = 0; i < n; i++) {
        append_list(g, pre, pres[i]);
        RExpr *ne = exprs[i];
        bool later = false;
        for (isize j = i + 1; j < n; j++) {
          if (pres[j]->len > 0 || expr_has_effect(g, exprs[j]) ||
              expr_may_abort(g, exprs[j])) {
            later = true;
            break;
          }
        }
        if (expr_has_effect(g, ne) || later)
          ne = spill_to_tmp(g, pre, ne, paren->line);
        if (i == 0)
          ce = ne;
        else
          *Push(g->arena, rargs) = ne;
      }
      out->expr = newRExpr(g, RCall(ce, *paren, rargs));
    }
    of(RGet, object, name) {
      LoweredExpr o;
      lower_expr(g, *object, pre, &o);
      if (g->hadError)
        return;
      out->expr = newRExpr(g, RGet(o.expr, *name));
    }
    of(RSet, object, name, value, endLine) {
      LoweredExpr o;
      lower_expr(g, *object, pre, &o);
      if (g->hadError)
        return;
      RExpr *objExpr = spill_to_tmp(g, pre, o.expr, name->line);
      RStmtList *vpre = New(g->arena, RStmtList, 1);
      LoweredExpr v;
      lower_expr(g, *value, vpre, &v);
      if (g->hadError)
        return;
      append_list(g, pre, vpre);
      out->expr = newRExpr(g, RSet(objExpr, *name, v.expr, *endLine));
    }
    of(RInvoke, object, name, paren, args) {
      RExprList *callArgs = *args;
      isize n = callArgs->len + 1;
      RStmtList **pres = New(g->arena, RStmtList *, n, NO_INIT);
      RExpr **exprs = New(g->arena, RExpr *, n, NO_INIT);
      pres[0] = New(g->arena, RStmtList, 1);
      LoweredExpr r;
      lower_expr(g, *object, pres[0], &r);
      if (g->hadError)
        return;
      exprs[0] = r.expr;
      for (isize i = 0; i < callArgs->len; i++) {
        pres[i + 1] = New(g->arena, RStmtList, 1);
        LoweredExpr a;
        lower_expr(g, callArgs->data[i], pres[i + 1], &a);
        if (g->hadError)
          return;
        exprs[i + 1] = a.expr;
      }
      RExpr *receiver = NULL;
      RExprList *rargs = New(g->arena, RExprList, 1);
      for (isize i = 0; i < n; i++) {
        append_list(g, pre, pres[i]);
        RExpr *ne = exprs[i];
        bool later = false;
        for (isize j = i + 1; j < n; j++) {
          if (pres[j]->len > 0 || expr_has_effect(g, exprs[j]) ||
              expr_may_abort(g, exprs[j])) {
            later = true;
            break;
          }
        }
        if (expr_has_effect(g, ne) || later)
          ne = spill_to_tmp(g, pre, ne, paren->line);
        if (i == 0)
          receiver = ne;
        else
          *Push(g->arena, rargs) = ne;
      }
      out->expr = newRExpr(g, RInvoke(receiver, *name, *paren, rargs));
    }
    of(RSuper, keyword, method, thisUid, superUid) {
      (void)keyword;
      (void)method;
      (void)thisUid;
      (void)superUid;
      out->expr = e;
    }
    of(RSuperInvoke, keyword, method, paren, thisUid, superUid, args) {
      RExprList *callArgs = *args;
      isize n = callArgs->len;
      RStmtList **pres = New(g->arena, RStmtList *, n, NO_INIT);
      RExpr **exprs = New(g->arena, RExpr *, n, NO_INIT);
      for (isize i = 0; i < n; i++) {
        pres[i] = New(g->arena, RStmtList, 1);
        LoweredExpr a;
        lower_expr(g, callArgs->data[i], pres[i], &a);
        if (g->hadError)
          return;
        exprs[i] = a.expr;
      }
      RExprList *rargs = New(g->arena, RExprList, 1);
      for (isize i = 0; i < n; i++) {
        append_list(g, pre, pres[i]);
        RExpr *ne = exprs[i];
        bool later = false;
        for (isize j = i + 1; j < n; j++) {
          if (pres[j]->len > 0 || expr_has_effect(g, exprs[j]) ||
              expr_may_abort(g, exprs[j])) {
            later = true;
            break;
          }
        }
        if (expr_has_effect(g, ne) || later)
          ne = spill_to_tmp(g, pre, ne, paren->line);
        *Push(g->arena, rargs) = ne;
      }
      out->expr = newRExpr(g, RSuperInvoke(*keyword, *method, *paren, *thisUid,
                                           *superUid, rargs));
    }
  }
}

static void lower_stmt(CGen *g, RStmt *s, RStmtList *out);
static void lower_body(CGen *g, RStmtList *stmts, RStmtList *out);

static void lower_body(CGen *g, RStmtList *stmts, RStmtList *out) {
  // Floor reserve: lowering emits >= 1 flat stmt per resolved stmt (spilled
  // temps only add more). Keeps the common no-spill case relocation-free.
  Reserve(g->arena, out, out->len + stmts->len);
  for (isize i = 0; i < stmts->len; i++) {
    lower_stmt(g, stmts->data[i], out);
    if (g->hadError)
      return;
  }
}

// Statements lower to a spliced list; branches normalize to Blocks.
static void lower_stmt(CGen *g, RStmt *s, RStmtList *out) {
  if (g->hadError)
    return;
  match(*s) {
    of(RBlock, statements) {
      RStmtList *body = New(g->arena, RStmtList, 1);
      lower_body(g, *statements, body);
      if (g->hadError)
        return;
      *Push(g->arena, out) = newRStmt(g, RBlock(body));
    }
    of(RClass, name, superExpr, superToken, methods, uid, superUid) {
      RExpr *loweredSuper = NULL;
      if (*superExpr != NULL) {
        RStmtList *spre = New(g->arena, RStmtList, 1);
        LoweredExpr sx;
        lower_expr(g, *superExpr, spre, &sx);
        if (g->hadError)
          return;
        append_list(g, out, spre);
        loweredSuper = sx.expr;
      }
      CgenMethodList *oldMethods = *methods;
      CgenMethodList *newMethods = New(g->arena, CgenMethodList, 1);
      Reserve(g->arena, newMethods, oldMethods->len);
      for (isize i = 0; i < oldMethods->len; i++) {
        CgenMethod *m = &oldMethods->data[i];
        RStmtList *mbody = New(g->arena, RStmtList, 1);
        lower_body(g, m->body, mbody);
        if (g->hadError)
          return;
        CgenMethod nm = {m->name,          m->funcId, m->thisUid,
                         m->isInitializer, m->params, mbody};
        *Push(g->arena, newMethods) = nm;
      }
      *Push(g->arena, out) =
          newRStmt(g, RClass(*name, loweredSuper, *superToken, newMethods,
                             *uid, *superUid));
    }
    of(RExpression, expression) {
      RStmtList *pre = New(g->arena, RStmtList, 1);
      LoweredExpr x;
      lower_expr(g, *expression, pre, &x);
      if (g->hadError)
        return;
      append_list(g, out, pre);
      *Push(g->arena, out) = newRStmt(g, RExpression(x.expr));
    }
    of(RFunDecl, name, uid, funcId, params, body) {
      RStmtList *rbody = New(g->arena, RStmtList, 1);
      lower_body(g, *body, rbody);
      if (g->hadError)
        return;
      *Push(g->arena, out) =
          newRStmt(g, RFunDecl(*name, *uid, *funcId, *params, rbody));
    }
    of(RIf, condition, thenBranch, elseBranch) {
      RStmtList *cpre = New(g->arena, RStmtList, 1);
      LoweredExpr c;
      lower_expr(g, *condition, cpre, &c);
      if (g->hadError)
        return;
      RStmtList *tb = New(g->arena, RStmtList, 1);
      lower_stmt(g, *thenBranch, tb);
      if (g->hadError)
        return;
      RStmt *elseB = NULL;
      if (*elseBranch != NULL) {
        RStmtList *eb = New(g->arena, RStmtList, 1);
        lower_stmt(g, *elseBranch, eb);
        if (g->hadError)
          return;
        elseB = newRStmt(g, RBlock(eb));
      }
      append_list(g, out, cpre);
      *Push(g->arena, out) =
          newRStmt(g, RIf(c.expr, newRStmt(g, RBlock(tb)), elseB));
    }
    of(RPrint, expression) {
      RStmtList *pre = New(g->arena, RStmtList, 1);
      LoweredExpr x;
      lower_expr(g, *expression, pre, &x);
      if (g->hadError)
        return;
      append_list(g, out, pre);
      *Push(g->arena, out) = newRStmt(g, RPrint(x.expr));
    }
    of(RReturn, keyword, value) {
      if (*value == NULL) {
        *Push(g->arena, out) = s;
      } else {
        RStmtList *pre = New(g->arena, RStmtList, 1);
        LoweredExpr x;
        lower_expr(g, *value, pre, &x);
        if (g->hadError)
          return;
        append_list(g, out, pre);
        *Push(g->arena, out) = newRStmt(g, RReturn(*keyword, x.expr));
      }
    }
    of(RVarDecl, token, uid, initializer) {
      if (*initializer == NULL) {
        *Push(g->arena, out) = s;
      } else {
        RStmtList *pre = New(g->arena, RStmtList, 1);
        LoweredExpr x;
        lower_expr(g, *initializer, pre, &x);
        if (g->hadError)
          return;
        append_list(g, out, pre);
        *Push(g->arena, out) = newRStmt(g, RVarDecl(*token, *uid, x.expr));
      }
    }
    of(RWhile, condition, body, pre) {
      (void)pre;
      RStmtList *cpre = New(g->arena, RStmtList, 1);
      LoweredExpr c;
      lower_expr(g, *condition, cpre, &c);
      if (g->hadError)
        return;
      RStmtList *bb = New(g->arena, RStmtList, 1);
      lower_stmt(g, *body, bb);
      if (g->hadError)
        return;
      // Condition pre-statements stay INSIDE the loop: they re-evaluate
      // every iteration (logical operators lower to temp + branch).
      *Push(g->arena, out) =
          newRStmt(g, RWhile(c.expr, newRStmt(g, RBlock(bb)), cpre));
    }
  }
}

// ---- Pass 4: emit-c (L_flat -> C text, via arena astr) ----

static bool in_subtree(CGen *g, int f, int root) {
  while (f != root && f > 0)
    f = g->funcParent->data[f - 1];
  return f == root;
}

// Environment for function G: uids used anywhere in G's subtree whose
// declaration lives outside it (globals excluded: accessed directly).
// Ancestor functions between G and the declaration get the same entry,
// forming the upvalue chain.
static void build_envs(CGen *g, CgenEnvList *envs) {
  for (int fid = 1; fid <= g->funcCount; fid++) {
    CgenEnv e = {fid, NULL};
    e.uids = New(g->arena, IntList, 1);
    for (isize i = 0; i < g->useUid->len; i++) {
      int uid = g->useUid->data[i];
      int user = g->useFunc->data[i];
      if (uid <= 0 || !in_subtree(g, user, fid))
        continue;
      if (uid_is_global(g, uid))
        continue;
      if (in_subtree(g, uid_func(g, uid), fid))
        continue;
      bool seen = false;
      for (isize j = 0; j < e.uids->len; j++) {
        if (e.uids->data[j] == uid) {
          seen = true;
          break;
        }
      }
      if (!seen)
        *Push(g->arena, e.uids) = uid;
    }
    *Push(g->arena, envs) = e;
  }
}

static int env_index(CgenEnvList *envs, int funcId, int uid) {
  for (isize i = 0; i < envs->len; i++) {
    if (envs->data[i].funcId != funcId)
      continue;
    for (isize j = 0; j < envs->data[i].uids->len; j++) {
      if (envs->data[i].uids->data[j] == uid)
        return (int)j;
    }
  }
  return -1;
}

static int env_count(CgenEnvList *envs, int funcId) {
  for (isize i = 0; i < envs->len; i++) {
    if (envs->data[i].funcId == funcId)
      return (int)envs->data[i].uids->len;
  }
  return 0;
}

static bool is_tmp(Token tok) {
  return tok.length == 2 && memcmp(tok.start, "$t", 2) == 0;
}

static astr emit_cstring(CGen *g, const char *chars, int length);

static astr emit_name(CGen *g, Token tok, int uid) {
  if (is_tmp(tok))
    return astr_format(g->arena, "_lox_t%d", uid);
  return astr_format(g->arena, "_lox_%.*s_%d", tok.length, tok.start, uid);
}

static astr emit_dname(CGen *g, Token tok, int uid) {
  return astr_format(g->arena, "_lox_def_%.*s_%d", tok.length, tok.start, uid);
}

// Read access for a resolved variable in the function being emitted.
static astr emit_var_read(CGen *g, Token tok, int uid) {
  if (uid < 0) {
    astr out = astr("lox_undefined(");
    out = astr_concat(g->arena, out, emit_cstring(g, tok.start, tok.length));
    return astr_concat(g->arena, out, astr_format(g->arena, ", %d)", tok.line));
  }
  if (uid_is_global(g, uid)) {
    astr out = astr("(");
    out = astr_concat(g->arena, out, emit_dname(g, tok, uid));
    out = astr_concat(g->arena, out, astr(" ? "));
    out = astr_concat(g->arena, out, emit_name(g, tok, uid));
    out = astr_concat(g->arena, out, astr(" : lox_undefined("));
    out = astr_concat(g->arena, out, emit_cstring(g, tok.start, tok.length));
    return astr_concat(g->arena, out,
                       astr_format(g->arena, ", %d))", tok.line));
  }
  if (is_tmp(tok))
    return emit_name(g, tok, uid);
  if (uid_func(g, uid) == g->emitFunc) {
    if (uid_is_boxed(g, uid)) {
      astr out = emit_name(g, tok, uid);
      return astr_concat(g->arena, out, astr("->value"));
    }
    return emit_name(g, tok, uid);
  }
  int k = env_index(g->envs, g->emitFunc, uid);
  if (k < 0) {
    cgen_error(g, tok.line, "internal: missing upvalue");
    return (astr){0};
  }
  return astr_format(g->arena, "(*self->upvalues[%d])", k);
}

// Assignment target for a resolved variable. rhs is already-emitted text.
static astr emit_assign(CGen *g, Token tok, int uid, astr rhs) {
  if (uid < 0) {
    astr out = astr("(");
    out = astr_concat(g->arena, out, rhs);
    out = astr_concat(g->arena, out, astr(", lox_undefined("));
    out = astr_concat(g->arena, out, emit_cstring(g, tok.start, tok.length));
    return astr_concat(g->arena, out,
                       astr_format(g->arena, ", %d))", tok.line));
  }
  if (uid_is_global(g, uid)) {
    astr out = astr("lox_setglobal(&");
    out = astr_concat(g->arena, out, emit_name(g, tok, uid));
    out = astr_concat(g->arena, out, astr(", &"));
    out = astr_concat(g->arena, out, emit_dname(g, tok, uid));
    out = astr_concat(g->arena, out, astr(", "));
    out = astr_concat(g->arena, out, emit_cstring(g, tok.start, tok.length));
    out = astr_concat(g->arena, out, astr_format(g->arena, ", %d, ", tok.line));
    out = astr_concat(g->arena, out, rhs);
    return astr_concat(g->arena, out, astr(")"));
  }
  if (is_tmp(tok) || uid_func(g, uid) == g->emitFunc) {
    astr out = astr("(");
    if (uid_is_boxed(g, uid) && !is_tmp(tok)) {
      out = astr_concat(g->arena, out, emit_name(g, tok, uid));
      out = astr_concat(g->arena, out, astr("->value = "));
    } else {
      out = astr_concat(g->arena, out, emit_name(g, tok, uid));
      out = astr_concat(g->arena, out, astr(" = "));
    }
    out = astr_concat(g->arena, out, rhs);
    return astr_concat(g->arena, out, astr(")"));
  }
  int k = env_index(g->envs, g->emitFunc, uid);
  if (k < 0) {
    cgen_error(g, tok.line, "internal: missing upvalue");
    return (astr){0};
  }
  astr out = astr_format(g->arena, "((*self->upvalues[%d]) = ", k);
  out = astr_concat(g->arena, out, rhs);
  return astr_concat(g->arena, out, astr(")"));
}

// Cell-pointer expression for wiring a captured uid into a new closure,
// from the function being emitted (the declaration site).
static astr emit_cell_ptr(CGen *g, int uid) {
  Token tok = g->uidToken->data[uid - 1];
  if (uid_func(g, uid) == g->emitFunc) {
    astr out = astr("&");
    out = astr_concat(g->arena, out, emit_name(g, tok, uid));
    return astr_concat(g->arena, out, astr("->value"));
  }
  int k = env_index(g->envs, g->emitFunc, uid);
  if (k < 0) {
    cgen_error(g, tok.line, "internal: missing upvalue");
    return (astr){0};
  }
  return astr_format(g->arena, "self->upvalues[%d]", k);
}

static astr emit_indent(CGen *g, int depth) {
  if (depth <= 0)
    return (astr){0};
  isize n = (isize)depth * 2;
  char *buf = New(g->arena, char, n, NO_INIT);
  memset(buf, ' ', (size_t)n);
  return (astr){buf, n};
}

// Streaming writes: the driver and nested control flow go straight to the
// output file statement-by-statement under scoped arenas, so generated text
// never piles up in the long-lived arena.
static void write_astr(CGen *g, astr s) {
  if (s.len > 0)
    fwrite(s.data, 1, (size_t)s.len, g->out);
}

static void write_str(CGen *g, const char *s) { fputs(s, g->out); }

static astr emit_expr(CGen *g, RExpr *e);
static astr emit_stmt(CGen *g, RStmt *s, int depth);
static bool emit_stmt_stream(CGen *g, RStmt *s, int depth);
static bool emit_class_stream(CGen *g, Token name, int uid, RExpr *superExpr,
                              Token superToken, int superUid,
                              CgenMethodList *methods, int depth);

// Write a plain statement through a scoped scratch so transients do not
// outlive it. The caller supplies any framing (newline) itself.
static bool emit_plain_stmt_stream(CGen *g, RStmt *s, int depth) {
  ScopedTo(g->arena, scratch);
  CGen sg = *g;
  sg.arena = scratch;
  astr text = emit_stmt(&sg, s, depth);
  if (sg.hadError) {
    g->hadError = true;
    return false;
  }
  write_astr(g, text);
  return true;
}

static void write_indent_file(CGen *g, int depth) {
  for (int i = 0; i < depth; i++)
    write_str(g, "  ");
}

static bool emit_expr_scoped(CGen *g, RExpr *e) {
  ScopedTo(g->arena, scratch);
  CGen sg = *g;
  sg.arena = scratch;
  astr text = emit_expr(&sg, e);
  if (sg.hadError) {
    g->hadError = true;
    return false;
  }
  write_astr(g, text);
  return true;
}

// Stream a branch/block directly to the file so a large nested body does not
// need to be assembled in one scratch buffer.
static bool emit_branch_stream(CGen *g, RStmt *s, int depth) {
  match(*s) {
    of(RBlock, statements) {
      RStmtList *body = *statements;
      write_str(g, "{\n");
      for (isize i = 0; i < body->len; i++) {
        if (!emit_stmt_stream(g, body->data[i], depth + 1))
          return false;
        write_str(g, "\n");
      }
      write_indent_file(g, depth);
      write_str(g, "}");
      return true;
    }
    of(RExpression, expression) { (void)expression; }
    of(RFunDecl, name, uid, funcId, params, body) {
      (void)name;
      (void)uid;
      (void)funcId;
      (void)params;
      (void)body;
    }
    of(RIf, condition, thenBranch, elseBranch) {
      (void)condition;
      (void)thenBranch;
      (void)elseBranch;
    }
    of(RPrint, expression) { (void)expression; }
    of(RReturn, keyword, value) {
      (void)keyword;
      (void)value;
    }
    of(RVarDecl, token, uid, initializer) {
      (void)token;
      (void)uid;
      (void)initializer;
    }
    of(RClass, name, superExpr, superToken, methods, uid, superUid) {
      (void)name;
      (void)uid;
      (void)superExpr;
      (void)superToken;
      (void)superUid;
      (void)methods;
    }
    of(RWhile, condition, body, pre) {
      (void)condition;
      (void)body;
      (void)pre;
    }
  }
  return emit_stmt_stream(g, s, depth);
}

// Stream one statement, discarding its transient text when it returns. The
// caller supplies any framing (newline) itself. Control flow streams its
// blocks directly and keeps only per-expression/per-plain-statement scopes.
static bool emit_stmt_stream(CGen *g, RStmt *s, int depth) {
  if (g->hadError)
    return false;
  match(*s) {
    of(RBlock, statements) {
      (void)statements;
      write_indent_file(g, depth);
      return emit_branch_stream(g, s, depth);
    }
    of(RExpression, expression) {
      (void)expression;
      return emit_plain_stmt_stream(g, s, depth);
    }
    of(RFunDecl, name, uid, funcId, params, body) {
      (void)name;
      (void)uid;
      (void)funcId;
      (void)params;
      (void)body;
      return emit_plain_stmt_stream(g, s, depth);
    }
    of(RIf, condition, thenBranch, elseBranch) {
      write_indent_file(g, depth);
      write_str(g, "if (!lox_is_falsey(");
      if (!emit_expr_scoped(g, *condition))
        return false;
      write_str(g, ")) ");
      if (!emit_branch_stream(g, *thenBranch, depth))
        return false;
      if (*elseBranch != NULL) {
        write_str(g, " else ");
        if (!emit_branch_stream(g, *elseBranch, depth))
          return false;
      }
      return true;
    }
    of(RPrint, expression) {
      (void)expression;
      return emit_plain_stmt_stream(g, s, depth);
    }
    of(RReturn, keyword, value) {
      (void)keyword;
      (void)value;
      return emit_plain_stmt_stream(g, s, depth);
    }
    of(RVarDecl, token, uid, initializer) {
      (void)token;
      (void)uid;
      (void)initializer;
      return emit_plain_stmt_stream(g, s, depth);
    }
    of(RClass, name, superExpr, superToken, methods, uid, superUid) {
      return emit_class_stream(g, *name, *uid, *superExpr, *superToken,
                               *superUid, *methods, depth);
    }
    of(RWhile, condition, body, pre) {
      RStmtList *preStmts = *pre;
      write_indent_file(g, depth);
      write_str(g, "for (;;) {\n");
      for (isize i = 0; i < preStmts->len; i++) {
        if (!emit_stmt_stream(g, preStmts->data[i], depth + 1))
          return false;
        write_str(g, "\n");
      }
      write_indent_file(g, depth + 1);
      write_str(g, "if (lox_is_falsey(");
      if (!emit_expr_scoped(g, *condition))
        return false;
      write_str(g, ")) break;\n");
      write_indent_file(g, depth + 1);
      if (!emit_branch_stream(g, *body, depth + 1))
        return false;
      write_str(g, "\n");
      write_indent_file(g, depth);
      write_str(g, "}");
      return true;
    }
  }
  return false;
}

static astr emit_cstring(CGen *g, const char *chars, int length) {
  // Single allocation: measure the escaped length first so a long literal
  // costs one buffer instead of one clone per character.
  isize total = 2; // opening + closing quote
  for (int i = 0; i < length; i++) {
    unsigned char c = (unsigned char)chars[i];
    if (c == '"' || c == '\\' || c == '\n')
      total += 2;
    else if (c >= 0x20 && c <= 0x7e)
      total += 1;
    else
      total += 4; // \ooo
  }
  char *buf = New(g->arena, char, total, NO_INIT);
  isize off = 0;
  buf[off++] = '"';
  for (int i = 0; i < length; i++) {
    unsigned char c = (unsigned char)chars[i];
    if (c == '"') {
      buf[off++] = '\\';
      buf[off++] = '"';
    } else if (c == '\\') {
      buf[off++] = '\\';
      buf[off++] = '\\';
    } else if (c == '\n') {
      buf[off++] = '\\';
      buf[off++] = 'n';
    } else if (c >= 0x20 && c <= 0x7e) {
      buf[off++] = (char)c;
    } else {
      buf[off++] = '\\';
      buf[off++] = (char)('0' + ((c >> 6) & 7));
      buf[off++] = (char)('0' + ((c >> 3) & 7));
      buf[off++] = (char)('0' + (c & 7));
    }
  }
  buf[off++] = '"';
  return (astr){buf, total};
}

static astr emit_value(CGen *g, Value v) {
  switch (v.type) {
  case VAL_BOOL:
    return astr_format(g->arena, "BOOL_VAL(%s)", AS_BOOL(v) ? "true" : "false");
  case VAL_NIL:
    return astr("NIL_VAL");
  case VAL_NUMBER:
    // %.17g round-trips every double through strtod; %g does not.
    return astr_format(g->arena, "NUMBER_VAL(%.17g)", AS_NUMBER(v));
  case VAL_OBJ: {
    // Core supports strings only; no other Obj types exist.
    ObjString *s = AS_STRING(v);
    astr out = astr("lox_string(");
    out = astr_concat(g->arena, out, emit_cstring(g, s->chars, s->length));
    out = astr_concat(g->arena, out, astr_format(g->arena, ", %d)", s->length));
    return out;
  }
  }
  return astr("NIL_VAL"); /* unreachable */
}

static astr emit_expr(CGen *g, RExpr *e);

static astr emit_binary(CGen *g, RExpr *l, Token op, RExpr *r) {
  astr la = emit_expr(g, l);
  if (g->hadError)
    return (astr){0};
  astr ra = emit_expr(g, r);
  if (g->hadError)
    return (astr){0};
  switch (op.type) {
  case TOKEN_BANG_EQUAL: {
    astr out = astr("lox_not(lox_equal(");
    out = astr_concat(g->arena, out, la);
    out = astr_concat(g->arena, out, astr(", "));
    out = astr_concat(g->arena, out, ra);
    return astr_concat(g->arena, out, astr("))"));
  }
  case TOKEN_GREATER_EQUAL: {
    astr out = astr_format(g->arena, "lox_not(lox_less(");
    out = astr_concat(g->arena, out, la);
    out = astr_concat(g->arena, out, astr(", "));
    out = astr_concat(g->arena, out, ra);
    out = astr_concat(g->arena, out, astr_format(g->arena, ", %d))", op.line));
    return out;
  }
  case TOKEN_LESS_EQUAL: {
    astr out = astr_format(g->arena, "lox_not(lox_greater(");
    out = astr_concat(g->arena, out, la);
    out = astr_concat(g->arena, out, astr(", "));
    out = astr_concat(g->arena, out, ra);
    out = astr_concat(g->arena, out, astr_format(g->arena, ", %d))", op.line));
    return out;
  }
  default: {
    const char *helper = NULL;
    bool needsLine = true;
    switch (op.type) {
    case TOKEN_PLUS:
      helper = "lox_add";
      break;
    case TOKEN_MINUS:
      helper = "lox_sub";
      break;
    case TOKEN_STAR:
      helper = "lox_mul";
      break;
    case TOKEN_SLASH:
      helper = "lox_div";
      break;
    case TOKEN_EQUAL_EQUAL:
      helper = "lox_equal";
      needsLine = false;
      break;
    case TOKEN_GREATER:
      helper = "lox_greater";
      break;
    case TOKEN_LESS:
      helper = "lox_less";
      break;
    default:
      cgen_error(g, op.line, "internal: bad binary operator");
      return (astr){0};
    }
    astr out = astr_format(g->arena, "%s(", helper);
    out = astr_concat(g->arena, out, la);
    out = astr_concat(g->arena, out, astr(", "));
    out = astr_concat(g->arena, out, ra);
    if (needsLine)
      out = astr_concat(g->arena, out, astr_format(g->arena, ", %d", op.line));
    return astr_concat(g->arena, out, astr(")"));
  }
  }
}

static astr emit_uid_read(CGen *g, int uid) {
  Token tok = g->uidToken->data[uid - 1];
  return emit_var_read(g, tok, uid);
}

static astr emit_expr(CGen *g, RExpr *e) {
  if (g->hadError)
    return (astr){0};
  match(*e) {
    of(RLiteral, value) { return emit_value(g, *value); }
    of(RVar, token, uid) { return emit_var_read(g, *token, *uid); }
    of(RAssign, token, uid, value) {
      astr rhs = emit_expr(g, *value);
      if (g->hadError)
        return (astr){0};
      return emit_assign(g, *token, *uid, rhs);
    }
    of(RBinary, left, op, right) { return emit_binary(g, *left, *op, *right); }
    of(RGrouping, inner) {
      astr out = astr("(");
      out = astr_concat(g->arena, out, emit_expr(g, *inner));
      return astr_concat(g->arena, out, astr(")"));
    }
    of(RLogical, left, op, right) {
      (void)left;
      (void)right;
      cgen_error(g, op->line, "internal: unlowered logical operator");
      return (astr){0};
    }
    of(RUnary, op, right) {
      if (op->type == TOKEN_BANG) {
        astr out = astr("lox_not(");
        out = astr_concat(g->arena, out, emit_expr(g, *right));
        return astr_concat(g->arena, out, astr(")"));
      }
      if (op->type == TOKEN_MINUS) {
        astr out = astr_format(g->arena, "lox_negate(");
        out = astr_concat(g->arena, out, emit_expr(g, *right));
        out = astr_concat(g->arena, out,
                          astr_format(g->arena, ", %d)", op->line));
        return out;
      }
      cgen_error(g, op->line, "internal: bad unary operator");
      return (astr){0};
    }
    of(RCall, callee, paren, args) {
      RExprList *callArgs = *args;
      astr c = emit_expr(g, *callee);
      if (g->hadError)
        return (astr){0};
      if (callArgs->len == 0) {
        return astr_format(g->arena, "lox_call(%.*s, (Value*)0, 0, %d)",
                           (int)c.len, c.data, paren->line);
      }
      astr out = astr_format(g->arena, "lox_call(%.*s, (Value[]){", (int)c.len,
                             c.data);
      for (isize i = 0; i < callArgs->len; i++) {
        if (i > 0)
          out = astr_concat(g->arena, out, astr(", "));
        out = astr_concat(g->arena, out, emit_expr(g, callArgs->data[i]));
        if (g->hadError)
          return (astr){0};
      }
      return astr_concat(
          g->arena, out,
          astr_format(g->arena, "}, %d, %d)", (int)callArgs->len, paren->line));
    }
    of(RGet, object, name) {
      astr obj = emit_expr(g, *object);
      if (g->hadError)
        return (astr){0};
      astr out = astr("lox_get_property(");
      out = astr_concat(g->arena, out, obj);
      out = astr_concat(g->arena, out, astr(", "));
      out = astr_concat(g->arena, out,
                        emit_cstring(g, name->start, name->length));
      out = astr_concat(
          g->arena, out,
          astr_format(g->arena, ", %d, %d)", name->length, name->line));
      return out;
    }
    of(RSet, object, name, value, endLine) {
      astr obj = emit_expr(g, *object);
      if (g->hadError)
        return (astr){0};
      astr val = emit_expr(g, *value);
      if (g->hadError)
        return (astr){0};
      astr out = astr("lox_set_property(");
      out = astr_concat(g->arena, out, obj);
      out = astr_concat(g->arena, out, astr(", "));
      out = astr_concat(g->arena, out,
                        emit_cstring(g, name->start, name->length));
      out = astr_concat(g->arena, out,
                        astr_format(g->arena, ", %d, ", name->length));
      out = astr_concat(g->arena, out, val);
      out = astr_concat(g->arena, out,
                        astr_format(g->arena, ", %d)", *endLine));
      return out;
    }
    of(RInvoke, object, name, paren, args) {
      RExprList *callArgs = *args;
      astr obj = emit_expr(g, *object);
      if (g->hadError)
        return (astr){0};
      astr out = astr("lox_invoke(");
      out = astr_concat(g->arena, out, obj);
      out = astr_concat(g->arena, out, astr(", "));
      out = astr_concat(g->arena, out,
                        emit_cstring(g, name->start, name->length));
      out = astr_concat(g->arena, out,
                        astr_format(g->arena, ", %d, ", name->length));
      if (callArgs->len == 0) {
        out = astr_concat(g->arena, out, astr("(Value*)0, 0, "));
      } else {
        out = astr_concat(g->arena, out, astr("(Value[]){"));
        for (isize i = 0; i < callArgs->len; i++) {
          if (i > 0)
            out = astr_concat(g->arena, out, astr(", "));
          out = astr_concat(g->arena, out, emit_expr(g, callArgs->data[i]));
          if (g->hadError)
            return (astr){0};
        }
        out = astr_concat(g->arena, out, astr("}, "));
        out = astr_concat(g->arena, out,
                          astr_format(g->arena, "%d, ", (int)callArgs->len));
      }
      out =
          astr_concat(g->arena, out, astr_format(g->arena, "%d)", paren->line));
      return out;
    }
    of(RSuper, keyword, method, thisUid, superUid) {
      (void)keyword;
      astr thisv = emit_uid_read(g, *thisUid);
      if (g->hadError)
        return (astr){0};
      astr superv = emit_uid_read(g, *superUid);
      if (g->hadError)
        return (astr){0};
      astr out = astr("lox_super_get(");
      out = astr_concat(g->arena, out, thisv);
      out = astr_concat(g->arena, out, astr(", "));
      out = astr_concat(g->arena, out, superv);
      out = astr_concat(g->arena, out, astr(", "));
      out = astr_concat(g->arena, out,
                        emit_cstring(g, method->start, method->length));
      out = astr_concat(
          g->arena, out,
          astr_format(g->arena, ", %d, %d)", method->length, method->line));
      return out;
    }
    of(RSuperInvoke, keyword, method, paren, thisUid, superUid, args) {
      (void)keyword;
      RExprList *callArgs = *args;
      astr thisv = emit_uid_read(g, *thisUid);
      if (g->hadError)
        return (astr){0};
      astr superv = emit_uid_read(g, *superUid);
      if (g->hadError)
        return (astr){0};
      astr out = astr("lox_super_invoke(");
      out = astr_concat(g->arena, out, thisv);
      out = astr_concat(g->arena, out, astr(", "));
      out = astr_concat(g->arena, out, superv);
      out = astr_concat(g->arena, out, astr(", "));
      out = astr_concat(g->arena, out,
                        emit_cstring(g, method->start, method->length));
      out = astr_concat(g->arena, out,
                        astr_format(g->arena, ", %d, ", method->length));
      if (callArgs->len == 0) {
        out = astr_concat(g->arena, out, astr("(Value*)0, 0, "));
      } else {
        out = astr_concat(g->arena, out, astr("(Value[]){"));
        for (isize i = 0; i < callArgs->len; i++) {
          if (i > 0)
            out = astr_concat(g->arena, out, astr(", "));
          out = astr_concat(g->arena, out, emit_expr(g, callArgs->data[i]));
          if (g->hadError)
            return (astr){0};
        }
        out = astr_concat(g->arena, out, astr("}, "));
        out = astr_concat(g->arena, out,
                          astr_format(g->arena, "%d, ", (int)callArgs->len));
      }
      out =
          astr_concat(g->arena, out, astr_format(g->arena, "%d)", paren->line));
      return out;
    }
  }
  return (astr){0}; /* unreachable */
}

static bool write_var_read_file(CGen *g, Token tok, int uid) {
  ScopedTo(g->arena, scratch);
  CGen sg = *g;
  sg.arena = scratch;
  astr text = emit_var_read(&sg, tok, uid);
  if (sg.hadError) {
    g->hadError = true;
    return false;
  }
  write_astr(g, text);
  return true;
}

static bool write_name_file(CGen *g, Token tok, int uid) {
  ScopedTo(g->arena, scratch);
  CGen sg = *g;
  sg.arena = scratch;
  astr text = emit_name(&sg, tok, uid);
  if (sg.hadError) {
    g->hadError = true;
    return false;
  }
  write_astr(g, text);
  return true;
}

static bool write_dname_file(CGen *g, Token tok, int uid) {
  ScopedTo(g->arena, scratch);
  CGen sg = *g;
  sg.arena = scratch;
  astr text = emit_dname(&sg, tok, uid);
  if (sg.hadError) {
    g->hadError = true;
    return false;
  }
  write_astr(g, text);
  return true;
}

static bool write_cstring_file(CGen *g, const char *chars, int length) {
  ScopedTo(g->arena, scratch);
  CGen sg = *g;
  sg.arena = scratch;
  astr text = emit_cstring(&sg, chars, length);
  if (sg.hadError) {
    g->hadError = true;
    return false;
  }
  write_astr(g, text);
  return true;
}

static bool write_cell_ptr_file(CGen *g, int uid) {
  ScopedTo(g->arena, scratch);
  CGen sg = *g;
  sg.arena = scratch;
  astr text = emit_cell_ptr(&sg, uid);
  if (sg.hadError) {
    g->hadError = true;
    return false;
  }
  write_astr(g, text);
  return true;
}

static bool emit_class_stream(CGen *g, Token name, int uid, RExpr *superExpr,
                              Token superToken, int superUid,
                              CgenMethodList *methods, int depth) {
  bool isGlobal = uid_is_global(g, uid);
  bool boxed = uid_is_boxed(g, uid);
  char buf[96];

  write_indent_file(g, depth);
  if (isGlobal) {
    if (!write_name_file(g, name, uid))
      return false;
    write_str(g, " = lox_class(");
    if (!write_cstring_file(g, name.start, name.length))
      return false;
    snprintf(buf, sizeof(buf), ", %d);\n", (int)name.length);
    write_str(g, buf);
    write_indent_file(g, depth);
    if (!write_dname_file(g, name, uid))
      return false;
    write_str(g, " = true;");
  } else if (boxed) {
    write_str(g, "LoxCell* ");
    if (!write_name_file(g, name, uid))
      return false;
    write_str(g, " = lox_newcell(lox_class(");
    if (!write_cstring_file(g, name.start, name.length))
      return false;
    snprintf(buf, sizeof(buf), ", %d));\n", (int)name.length);
    write_str(g, buf);
    write_indent_file(g, depth);
    write_str(g, "(void)");
    if (!write_name_file(g, name, uid))
      return false;
    write_str(g, ";");
  } else {
    write_str(g, "Value ");
    if (!write_name_file(g, name, uid))
      return false;
    write_str(g, " = lox_class(");
    if (!write_cstring_file(g, name.start, name.length))
      return false;
    snprintf(buf, sizeof(buf), ", %d);\n", (int)name.length);
    write_str(g, buf);
    write_indent_file(g, depth);
    write_str(g, "(void)");
    if (!write_name_file(g, name, uid))
      return false;
    write_str(g, ";");
  }

  if (superExpr != NULL) {
    write_str(g, "\n");
    write_indent_file(g, depth);
    snprintf(buf, sizeof(buf), "Value _lox_sv_%d = ", superUid);
    write_str(g, buf);
    if (!emit_expr_scoped(g, superExpr))
      return false;
    write_str(g, ";\n");
    write_indent_file(g, depth);
    snprintf(buf, sizeof(buf), "(void)_lox_sv_%d;", superUid);
    write_str(g, buf);
    write_str(g, "\n");
    write_indent_file(g, depth);
    write_str(g, "lox_inherit(");
    if (!write_var_read_file(g, name, uid))
      return false;
    snprintf(buf, sizeof(buf), ", _lox_sv_%d, %d);", superUid, superToken.line);
    write_str(g, buf);

    if (uid_is_boxed(g, superUid)) {
      Token superTok = g->uidToken->data[superUid - 1];
      write_str(g, "\n");
      write_indent_file(g, depth);
      write_str(g, "LoxCell* ");
      if (!write_name_file(g, superTok, superUid))
        return false;
      snprintf(buf, sizeof(buf), " = lox_newcell(_lox_sv_%d);\n", superUid);
      write_str(g, buf);
      write_indent_file(g, depth);
      write_str(g, "(void)");
      if (!write_name_file(g, superTok, superUid))
        return false;
      write_str(g, ";");
    }
  }

  for (isize i = 0; i < methods->len; i++) {
    CgenMethod *m = &methods->data[i];
    int fid = m->funcId;
    int nup = env_count(g->envs, fid);
    write_str(g, "\n");
    write_indent_file(g, depth);
    snprintf(buf, sizeof(buf), "ObjCFun* _lox_cf_%d = newCFun(", fid);
    write_str(g, buf);
    if (!write_cstring_file(g, m->name.start, m->name.length))
      return false;
    snprintf(buf, sizeof(buf), ", %d, %d, lox_fn_%d, %d);", (int)m->name.length,
             (int)m->params->len, fid, nup);
    write_str(g, buf);
    for (int k = 0; k < nup; k++) {
      int cap = 0;
      for (isize j = 0; j < g->envs->len; j++) {
        if (g->envs->data[j].funcId == fid) {
          cap = g->envs->data[j].uids->data[k];
          break;
        }
      }
      write_str(g, "\n");
      write_indent_file(g, depth);
      snprintf(buf, sizeof(buf), "_lox_cf_%d->upvalues[%d] = ", fid, k);
      write_str(g, buf);
      if (!write_cell_ptr_file(g, cap))
        return false;
      write_str(g, ";");
    }
    write_str(g, "\n");
    write_indent_file(g, depth);
    write_str(g, "lox_method(");
    if (!write_var_read_file(g, name, uid))
      return false;
    write_str(g, ", ");
    if (!write_cstring_file(g, m->name.start, m->name.length))
      return false;
    snprintf(buf, sizeof(buf), ", %d, OBJ_VAL(_lox_cf_%d));",
             (int)m->name.length, fid);
    write_str(g, buf);
  }
  return true;
}

static astr emit_stmt(CGen *g, RStmt *s, int depth) {
  if (g->hadError)
    return (astr){0};
  astr ind = emit_indent(g, depth);
  match(*s) {
    of(RBlock, statements) {
      (void)statements;
      Assert(false && "control statements must stream");
      return (astr){0};
    }
    of(RExpression, expression) {
      astr out = astr_concat(g->arena, ind, astr("(void)("));
      out = astr_concat(g->arena, out, emit_expr(g, *expression));
      if (g->hadError)
        return (astr){0};
      return astr_concat(g->arena, out, astr(");"));
    }
    of(RFunDecl, name, uid, funcId, params, body) {
      (void)params;
      (void)body;
      // Declare the variable, then build the closure and assign it. Boxed
      // variables (captured, incl. self-recursion) get a heap cell first so
      // the closure can close over it.
      bool isGlobal = uid_is_global(g, *uid);
      bool boxed = uid_is_boxed(g, *uid);
      CgenParamList *fnParams = *params;
      int arity = (int)fnParams->len;
      int nup = env_count(g->envs, *funcId);
      // Compose: [cell decl] ObjCFun* cf; upvalues...; target = OBJ_VAL(cf);
      astr code = astr_concat(g->arena, ind, astr(""));
      if (boxed && !isGlobal) {
        code = astr_concat(g->arena, code, astr("LoxCell* "));
        code = astr_concat(g->arena, code, emit_name(g, *name, *uid));
        code = astr_concat(g->arena, code, astr(" = lox_newcell(NIL_VAL);\n"));
        code = astr_concat(g->arena, code, ind);
        code = astr_concat(g->arena, code, astr("(void)"));
        code = astr_concat(g->arena, code, emit_name(g, *name, *uid));
        code = astr_concat(g->arena, code, astr(";\n"));
        code = astr_concat(g->arena, code, ind);
      }
      code = astr_concat(g->arena, code,
                         astr_format(g->arena,
                                     "ObjCFun* _lox_cf_%d = newCFun(\"%.*s\", "
                                     "%d, %d, lox_fn_%d, %d);\n",
                                     *funcId, name->length, name->start,
                                     name->length, arity, *funcId, nup));
      for (int k = 0; k < nup; k++) {
        int cap = 0;
        for (isize i = 0; i < g->envs->len; i++) {
          if (g->envs->data[i].funcId == *funcId) {
            cap = g->envs->data[i].uids->data[k];
            break;
          }
        }
        code = astr_concat(g->arena, code, ind);
        code = astr_concat(
            g->arena, code,
            astr_format(g->arena, "_lox_cf_%d->upvalues[%d] = ", *funcId, k));
        code = astr_concat(g->arena, code, emit_cell_ptr(g, cap));
        if (g->hadError)
          return (astr){0};
        code = astr_concat(g->arena, code, astr(";\n"));
      }
      code = astr_concat(g->arena, code, ind);
      if (boxed) {
        code = astr_concat(g->arena, code, emit_name(g, *name, *uid));
        code = astr_concat(
            g->arena, code,
            astr_format(g->arena, "->value = OBJ_VAL(_lox_cf_%d);", *funcId));
      } else if (isGlobal) {
        code = astr_concat(g->arena, code, emit_name(g, *name, *uid));
        code = astr_concat(
            g->arena, code,
            astr_format(g->arena, " = OBJ_VAL(_lox_cf_%d);\n", *funcId));
        code = astr_concat(g->arena, code, ind);
        code = astr_concat(g->arena, code, emit_dname(g, *name, *uid));
        code = astr_concat(g->arena, code, astr(" = true;"));
      } else {
        code = astr_concat(g->arena, code, astr("Value "));
        code = astr_concat(g->arena, code, emit_name(g, *name, *uid));
        code = astr_concat(
            g->arena, code,
            astr_format(g->arena, " = OBJ_VAL(_lox_cf_%d);\n", *funcId));
        code = astr_concat(g->arena, code, ind);
        code = astr_concat(g->arena, code, astr("(void)"));
        code = astr_concat(g->arena, code, emit_name(g, *name, *uid));
        code = astr_concat(g->arena, code, astr(";"));
      }
      return code;
    }
    of(RIf, condition, thenBranch, elseBranch) {
      (void)condition;
      (void)thenBranch;
      (void)elseBranch;
      Assert(false && "control statements must stream");
      return (astr){0};
    }
    of(RPrint, expression) {
      astr out = astr_concat(g->arena, ind, astr("lox_print("));
      out = astr_concat(g->arena, out, emit_expr(g, *expression));
      if (g->hadError)
        return (astr){0};
      return astr_concat(g->arena, out, astr(");"));
    }
    of(RReturn, keyword, value) {
      (void)keyword;
      astr out = astr_concat(g->arena, ind, astr("return "));
      if (*value != NULL) {
        out = astr_concat(g->arena, out, emit_expr(g, *value));
        if (g->hadError)
          return (astr){0};
      } else if (g->emitInitializer) {
        out = astr_concat(g->arena, out, astr("receiver"));
      } else {
        out = astr_concat(g->arena, out, astr("NIL_VAL"));
      }
      return astr_concat(g->arena, out, astr(";"));
    }
    of(RVarDecl, token, uid, initializer) {
      bool isGlobal = uid_is_global(g, *uid);
      bool boxed = uid_is_boxed(g, *uid);
      astr init = astr("NIL_VAL");
      if (*initializer != NULL) {
        init = emit_expr(g, *initializer);
        if (g->hadError)
          return (astr){0};
      }
      if (isGlobal) {
        astr out = astr_concat(g->arena, ind, emit_name(g, *token, *uid));
        out = astr_concat(g->arena, out, astr(" = "));
        out = astr_concat(g->arena, out, init);
        out = astr_concat(g->arena, out, astr(";\n"));
        out = astr_concat(g->arena, out, ind);
        out = astr_concat(g->arena, out, emit_dname(g, *token, *uid));
        return astr_concat(g->arena, out, astr(" = true;"));
      }
      astr out = astr_concat(g->arena, ind, astr(""));
      if (boxed) {
        out = astr_concat(g->arena, out, astr("LoxCell* "));
        out = astr_concat(g->arena, out, emit_name(g, *token, *uid));
        out = astr_concat(g->arena, out, astr(" = lox_newcell("));
        out = astr_concat(g->arena, out, init);
        out = astr_concat(g->arena, out, astr(");\n"));
      } else {
        out = astr_concat(g->arena, out, astr("Value "));
        out = astr_concat(g->arena, out, emit_name(g, *token, *uid));
        out = astr_concat(g->arena, out, astr(" = "));
        out = astr_concat(g->arena, out, init);
        out = astr_concat(g->arena, out, astr(";\n"));
      }
      out = astr_concat(g->arena, out, ind);
      out = astr_concat(g->arena, out, astr("(void)"));
      out = astr_concat(g->arena, out, emit_name(g, *token, *uid));
      return astr_concat(g->arena, out, astr(";"));
    }
    of(RClass, name, superExpr, superToken, methods, uid, superUid) {
      (void)name;
      (void)uid;
      (void)superExpr;
      (void)superToken;
      (void)superUid;
      (void)methods;
      Assert(false && "class statements must stream");
      return (astr){0};
    }
    of(RWhile, condition, body, pre) {
      (void)condition;
      (void)body;
      (void)pre;
      Assert(false && "control statements must stream");
      return (astr){0};
    }
  }
  return (astr){0}; /* unreachable */
}

// ---- Driver ----

typedef struct {
  Token name;
  int funcId;
  int thisUid;
  bool isInitializer;
  CgenParamList *params;
  RStmtList *body;
} CgenFun;

typedef Slice(CgenFun) CgenFunList;

static void collect_funs_stmt(CGen *g, RStmt *s, CgenFunList *out);
static void collect_funs_list(CGen *g, RStmtList *stmts, CgenFunList *out) {
  // No Reserve here: function counts are typically tiny, and reserving
  // stmts->len would commit tens of MB for programs with no functions at
  // all. Geometric growth garbage stays proportional to actual funs.
  for (isize i = 0; i < stmts->len; i++)
    collect_funs_stmt(g, stmts->data[i], out);
}

static void collect_funs_stmt(CGen *g, RStmt *s, CgenFunList *out) {
  match(*s) {
    of(RBlock, statements) { collect_funs_list(g, *statements, out); }
    of(RExpression, expression) { (void)expression; }
    of(RClass, name, superExpr, superToken, methods, uid, superUid) {
      (void)name;
      (void)uid;
      (void)superExpr;
      (void)superToken;
      (void)superUid;
      CgenMethodList *methodList = *methods;
      for (isize i = 0; i < methodList->len; i++) {
        CgenMethod *m = &methodList->data[i];
        CgenFun f = {m->name,          m->funcId, m->thisUid,
                     m->isInitializer, m->params, m->body};
        *Push(g->arena, out) = f;
        collect_funs_list(g, m->body, out);
      }
    }
    of(RFunDecl, name, uid, funcId, params, body) {
      (void)uid;
      CgenFun f = {*name, *funcId, 0, false, *params, *body};
      *Push(g->arena, out) = f;
      collect_funs_list(g, *body, out);
    }
    of(RIf, condition, thenBranch, elseBranch) {
      (void)condition;
      collect_funs_stmt(g, *thenBranch, out);
      if (*elseBranch != NULL)
        collect_funs_stmt(g, *elseBranch, out);
    }
    of(RPrint, expression) { (void)expression; }
    of(RReturn, keyword, value) {
      (void)keyword;
      (void)value;
    }
    of(RVarDecl, token, uid, initializer) {
      (void)token;
      (void)uid;
      (void)initializer;
    }
    of(RWhile, condition, body, pre) {
      (void)condition;
      RStmtList *preStmts = *pre;
      collect_funs_stmt(g, *body, out);
      for (isize i = 0; i < preStmts->len; i++)
        collect_funs_stmt(g, preStmts->data[i], out);
    }
  }
}

// Write one collected function as a file-scope C function, streaming its
// body statement-by-statement: a scratch scope per statement keeps all
// transients off the long-lived arena, so a huge function costs O(1) extra
// RSS.
static void emit_function(CGen *g, CgenFun *f) {
  write_astr(
      g, astr_format(g->arena,
                     "static Value lox_fn_%d(ObjCFun* self, Value receiver, "
                     "Value* args, int argCount, int callLine) {\n",
                     f->funcId));
  write_astr(
      g,
      astr_format(g->arena,
                  "  if (argCount != %d) lox_arity(callLine, %d, argCount);\n",
                  (int)f->params->len, (int)f->params->len));
  write_str(g, "  (void)self; (void)receiver; (void)args;\n");
  for (isize i = 0; i < f->params->len; i++) {
    CgenParam *p = &f->params->data[i];
    Token tok = {p->name.type, p->name.start, p->name.length, p->name.line};
    if (uid_is_boxed(g, p->uid)) {
      write_str(g, "  LoxCell* ");
      write_astr(g, emit_name(g, tok, p->uid));
      write_astr(g,
                 astr_format(g->arena, " = lox_newcell(args[%d]);\n", (int)i));
    } else {
      write_str(g, "  Value ");
      write_astr(g, emit_name(g, tok, p->uid));
      write_astr(g, astr_format(g->arena, " = args[%d];\n", (int)i));
    }
    if (g->hadError)
      return;
    write_str(g, "  (void)");
    write_astr(g, emit_name(g, tok, p->uid));
    write_str(g, ";\n");
  }
  if (f->thisUid != 0) {
    Token tok = g->uidToken->data[f->thisUid - 1];
    if (uid_is_boxed(g, f->thisUid)) {
      write_str(g, "  LoxCell* ");
      write_astr(g, emit_name(g, tok, f->thisUid));
      write_str(g, " = lox_newcell(receiver);\n");
    } else {
      write_str(g, "  Value ");
      write_astr(g, emit_name(g, tok, f->thisUid));
      write_str(g, " = receiver;\n");
    }
    write_str(g, "  (void)");
    write_astr(g, emit_name(g, tok, f->thisUid));
    write_str(g, ";\n");
  }
  g->emitFunc = f->funcId;
  g->emitInitializer = f->isInitializer;
  for (isize i = 0; i < f->body->len; i++) {
    if (!emit_stmt_stream(g, f->body->data[i], 1))
      return;
    write_str(g, "\n");
  }
  g->emitInitializer = false;
  g->emitFunc = 0;
  if (f->isInitializer) {
    write_str(g, "  return receiver;\n}\n");
  } else {
    write_str(g, "  return NIL_VAL;\n}\n");
  }
}

bool cgen_write_c(FILE *out, Arena *arena, StmtList *prog) {
  CGen g = {0};
  g.arena = arena;
  g.out = out;
  g.uidFunc = New(arena, IntList, 1);
  g.uidGlobal = New(arena, BoolList, 1);
  g.uidCaptured = New(arena, BoolList, 1);
  g.uidToken = New(arena, TokenList, 1);
  g.useUid = New(arena, IntList, 1);
  g.useFunc = New(arena, IntList, 1);
  g.funcParent = New(arena, IntList, 1);
  g.constCounts = New(arena, IntList, 1);
  *Push(arena, g.constCounts) = 0; // script chunk (funcId 0)
  g.localCounts = New(arena, IntList, 1);
  *Push(arena, g.localCounts) = 1; // script compiler's reserved slot 0
  g.upvals = New(arena, CgenEnvList, 1);

  for (isize i = 0; i < prog->len; i++)
    check_stmt(&g, prog->data[i], (CheckCtx){0});
  if (g.hadError)
    return false;

  // Exact pre-count: every Var/Function/param binds one uid, every
  // Variable/Assign records one use. Reserving up front keeps all six
  // tables' backings at the tip (zero relocation garbage); lowered temps
  // may still grow geometrically past the reserve, bounded and rare.
  UidCounts uc = {0, 0};
  for (isize i = 0; i < prog->len; i++)
    count_stmt_uids(&uc, prog->data[i]);
  Reserve(arena, g.uidFunc, uc.decls + 1);
  Reserve(arena, g.uidGlobal, uc.decls + 1);
  Reserve(arena, g.uidCaptured, uc.decls + 1);
  Reserve(arena, g.uidToken, uc.decls + 1);
  Reserve(arena, g.useUid, uc.refs);
  Reserve(arena, g.useFunc, uc.refs);

  CgenScope *top = new_scope(&g, NULL, 0);
  top->isScriptDirect = true;

  // Predefine clock as a script global so `clock` / `clock()` resolve.
  Token clockTok;
  clockTok.type = TOKEN_IDENTIFIER;
  clockTok.start = "clock";
  clockTok.length = 5;
  clockTok.line = 1;
  g.clockUid = new_uid(&g, 0, clockTok, true);
  CgenBinding clockBind = {clockTok.start, clockTok.length, g.clockUid};
  *Push(arena, top->bindings) = clockBind;

  // Predeclare every top-level variable and function so references share
  // one runtime-checked global slot per name regardless of declaration
  // order or redefinition.
  for (isize i = 0; i < prog->len; i++) {
    match(*prog->data[i]) {
      of(Function, name, params, body) {
        (void)params;
        (void)body;
        if (scope_bind(&g, top, *name) == g.clockUid)
          g.clockDeclared = true;
      }
      of(Var, name, initializer) {
        (void)initializer;
        if (scope_bind(&g, top, *name) == g.clockUid)
          g.clockDeclared = true;
      }
      otherwise {}
    }
    if (g.hadError)
      return false;
  }

  RStmtList *resolved = New(arena, RStmtList, 1);
  resolve_list(&g, top, prog, resolved);
  // The AST is dead past resolve-scopes (R nodes borrow only the source text
  // and heap objects). Its bytes stay in the shared arena and are reclaimed
  // when the caller resets it for the next input.
  if (g.hadError)
    return false;

  RStmtList *flat = New(arena, RStmtList, 1);
  lower_body(&g, resolved, flat);
  if (g.hadError)
    return false;

  g.envs = New(arena, CgenEnvList, 1);
  build_envs(&g, g.envs);

  // File-scope C functions (collected pre-order, nested included).
  CgenFunList *funs = New(arena, CgenFunList, 1);
  collect_funs_list(&g, flat, funs);

  // Stream everything from here on: per-item scratch scopes build small
  // chunks that are written out and discarded, so the arena holds IR +
  // tables only, never the generated text.
  write_str(&g, "#include \"loxrt.h\"\n\n");
  // Script globals (script-direct uids with declarations).
  for (int uid = 1; uid <= g.uid; uid++) {
    if (!uid_is_global(&g, uid))
      continue;
    if (uid == g.clockUid) {
      bool used = g.clockDeclared;
      for (isize i = 0; i < g.useUid->len && !used; i++) {
        if (g.useUid->data[i] == uid) {
          used = true;
          break;
        }
      }
      if (!used)
        continue;
    }
    Token tok = g.uidToken->data[uid - 1];
    ScopedTo(g.arena, scratch);
    CGen sg = g;
    sg.arena = scratch;
    write_str(&sg, "static Value ");
    write_astr(&sg, emit_name(&sg, tok, uid));
    write_str(&sg, ";\nstatic bool ");
    write_astr(&sg, emit_dname(&sg, tok, uid));
    write_str(&sg, ";\n");
    if (sg.hadError) {
      g.hadError = true;
      return false;
    }
  }
  write_str(&g, "\n");
  for (isize i = 0; i < funs->len; i++) {
    ScopedTo(g.arena, scratch);
    CGen sg = g;
    sg.arena = scratch;
    write_astr(&sg, astr_format(
                        sg.arena,
                        "static Value lox_fn_%d(ObjCFun* self, Value receiver, "
                        "Value* args, int argCount, int callLine);\n",
                        funs->data[i].funcId));
  }
  write_str(&g, "\n");
  for (isize i = 0; i < funs->len; i++) {
    ScopedTo(g.arena, scratch);
    CGen sg = g;
    sg.arena = scratch;
    emit_function(&sg, &funs->data[i]);
    if (sg.hadError) {
      g.hadError = true;
      return false;
    }
    write_str(&g, "\n");
  }

  g.emitFunc = 0;
  write_str(&g, "int main(void) {\n  lox_init();\n");
  // Clock singleton into its global before user code runs.
  for (isize i = 0; i < g.useUid->len; i++) {
    if (g.useUid->data[i] == g.clockUid) {
      Token tok = g.uidToken->data[g.clockUid - 1];
      ScopedTo(g.arena, scratch);
      CGen sg = g;
      sg.arena = scratch;
      write_str(&sg, "  ");
      write_astr(&sg, emit_name(&sg, tok, g.clockUid));
      write_str(&sg, " = lox_clock();\n  ");
      write_astr(&sg, emit_dname(&sg, tok, g.clockUid));
      write_str(&sg, " = true;\n");
      if (sg.hadError) {
        g.hadError = true;
        return false;
      }
      break;
    }
  }
  for (isize i = 0; i < flat->len; i++) {
    if (!emit_stmt_stream(&g, flat->data[i], 1))
      return false;
    write_str(&g, "\n");
  }
  write_str(&g, "  lox_free();\n  return 0;\n}\n");

  return true;
}
