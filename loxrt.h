#ifndef clox_loxrt_h
#define clox_loxrt_h

// Runtime helpers for C code emitted by cgen. Operates on the reused
// Value/Obj runtime (value.c, object.c, memory.c). Error messages and the
// exit(70) code mirror vm.c.

#include <stdbool.h>
#include <stdlib.h>

#if defined(__GNUC__) || defined(__clang__)
#define LOXRT_NORETURN __attribute__((noreturn))
#else
#define LOXRT_NORETURN
#endif

#include "object.h"
#include "value.h"

void lox_init(void);
void lox_free(void);

// String literal: copies chars (like compiler.c:string via copyString).
Value lox_string(const char* chars, int length);

// Heap cell for a captured (closed-over) variable. Cells outlive the C
// frame that created them; closures share them by pointer.
typedef struct LoxCell {
  Value value;
  struct LoxCell* next;
} LoxCell;
extern LoxCell* lox_cells;

void lox_print(Value value);
void lox_arity(int line, int want, int got) LOXRT_NORETURN;
void lox_stack_overflow(int line) LOXRT_NORETURN;
Value lox_clock(void);

// Active Lox user call depth (the script frame is implicit frame 0).
extern int lox_call_depth;

// Runtime call-stack frames for clox-identical crash traces. Push updates
// the caller's current line and enforces the 64-frame limit.
void lox_push_frame(ObjCFun* function, int line);
void lox_pop_frame(void);

// Undefined-variable abort: mirrors the VM's OP_GET/SET_GLOBAL failure
// (message + exit 70). Lets generated code defer the check to runtime,
// exactly like the interpreter, instead of failing compilation.
Value lox_undefined(const char* name, int line) LOXRT_NORETURN;

// Cold fallbacks for the inline fast paths below (implemented in loxrt.c).
Value lox_add_slow(Value a, Value b, int line);
Value lox_call_slow(Value callee, Value* args, int argCount, int line);
void lox_number_error(int line) LOXRT_NORETURN;
void lox_operand_error(int line) LOXRT_NORETURN;

// OOP runtime helpers (classes, instances, fields, methods, inheritance).
Value lox_class(const char* name, int length);
void lox_inherit(Value subclass, Value superclass, int line);
void lox_method(Value klass, const char* name, int length, Value method);
Value lox_get_property(Value object, const char* name, int length, int line);
Value lox_set_property(Value object, const char* name, int length, Value value,
                       int line);
Value lox_invoke(Value receiver, const char* name, int length, Value* args,
                 int argCount, int line);
Value lox_super_get(Value receiver, Value superclass, const char* name,
                    int length, int line);
Value lox_super_invoke(Value receiver, Value superclass, const char* name,
                       int length, Value* args, int argCount, int line);

#ifndef LOXRT_SOURCE
static inline bool lox_is_falsey(Value value) {
  return IS_NIL(value) || (IS_BOOL(value) && !AS_BOOL(value));
}

static inline Value lox_not(Value value) {
  return BOOL_VAL(lox_is_falsey(value));
}

static inline Value lox_equal(Value a, Value b) {
  if (a.type != b.type) return BOOL_VAL(false);
  switch (a.type) {
    case VAL_BOOL:
      return BOOL_VAL(AS_BOOL(a) == AS_BOOL(b));
    case VAL_NIL:
      return BOOL_VAL(true);
    case VAL_NUMBER:
      return BOOL_VAL(AS_NUMBER(a) == AS_NUMBER(b));
    case VAL_OBJ:
      return BOOL_VAL(AS_OBJ(a) == AS_OBJ(b));
  }
  return BOOL_VAL(false);
}

static inline Value lox_add(Value a, Value b, int line) {
  if (IS_NUMBER(a) && IS_NUMBER(b)) {
    return NUMBER_VAL(AS_NUMBER(a) + AS_NUMBER(b));
  }
  return lox_add_slow(a, b, line);
}

static inline Value lox_sub(Value a, Value b, int line) {
  if (!IS_NUMBER(a) || !IS_NUMBER(b)) lox_number_error(line);
  return NUMBER_VAL(AS_NUMBER(a) - AS_NUMBER(b));
}

static inline Value lox_mul(Value a, Value b, int line) {
  if (!IS_NUMBER(a) || !IS_NUMBER(b)) lox_number_error(line);
  return NUMBER_VAL(AS_NUMBER(a) * AS_NUMBER(b));
}

static inline Value lox_div(Value a, Value b, int line) {
  if (!IS_NUMBER(a) || !IS_NUMBER(b)) lox_number_error(line);
  return NUMBER_VAL(AS_NUMBER(a) / AS_NUMBER(b));
}

static inline Value lox_negate(Value value, int line) {
  if (!IS_NUMBER(value)) lox_operand_error(line);
  return NUMBER_VAL(-AS_NUMBER(value));
}

static inline Value lox_greater(Value a, Value b, int line) {
  if (!IS_NUMBER(a) || !IS_NUMBER(b)) lox_number_error(line);
  return BOOL_VAL(AS_NUMBER(a) > AS_NUMBER(b));
}

static inline Value lox_less(Value a, Value b, int line) {
  if (!IS_NUMBER(a) || !IS_NUMBER(b)) lox_number_error(line);
  return BOOL_VAL(AS_NUMBER(a) < AS_NUMBER(b));
}

static inline LoxCell* lox_newcell(Value value) {
  LoxCell* cell = (LoxCell*)malloc(sizeof(LoxCell));
  if (cell == NULL) exit(1);
  cell->value = value;
  cell->next = lox_cells;
  lox_cells = cell;
  return cell;
}

static inline Value lox_call(Value callee, Value* args, int argCount, int line) {
  if (IS_CFUN(callee)) {
    ObjCFun* function = AS_CFUN(callee);
    if (argCount != function->arity) {
      lox_arity(line, function->arity, argCount);
    }
    lox_push_frame(function, line);
    Value result = function->function(
        function, function->hasReceiver ? function->receiver : NIL_VAL,
        args, argCount, line);
    lox_pop_frame();
    return result;
  }
  return lox_call_slow(callee, args, argCount, line);
}

static inline Value lox_setglobal(Value* slot, bool* defined, const char* name,
                                  int line, Value rhs) {
  if (!*defined) lox_undefined(name, line);
  *slot = rhs;
  return rhs;
}
#endif

#endif
