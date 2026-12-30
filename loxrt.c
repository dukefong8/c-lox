#define LOXRT_SOURCE
#include "loxrt.h"

#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "memory.h"
#include "object.h"
#include "vm.h"

LoxCell* lox_cells = NULL;
int lox_call_depth = 0;

// Matches clox FRAMES_MAX=64: frame 0 is the script itself.
#define LOX_FRAMES_MAX 64
typedef struct {
  const char* name; // NULL for script
  int line;
} LoxFrame;
static LoxFrame lox_frames[LOX_FRAMES_MAX];
static int lox_frame_count = 0;

void lox_init(void) {
  initVM();
  lox_call_depth = 0;
  lox_frame_count = 1;
  lox_frames[0].name = NULL;
  lox_frames[0].line = 0;
  // Generated C keeps every live Value in C locals, globals and malloc'd
  // cells — none of which the mark-sweep collector traces. Collecting
  // mid-run could free reachable strings, so the cgen path never collects;
  // everything is still freed by lox_free at exit.
  vm.nextGC = SIZE_MAX;
}

void lox_free(void) {
  freeVM();
  LoxCell* cell = lox_cells;
  while (cell != NULL) {
    LoxCell* next = cell->next;
    free(cell);
    cell = next;
  }
  lox_cells = NULL;
  lox_call_depth = 0;
  lox_frame_count = 0;
}

Value lox_string(const char* chars, int length) {
  return OBJ_VAL(copyString(chars, length));
}

static void lox_set_line(int line) {
  if (lox_frame_count > 0)
    lox_frames[lox_frame_count - 1].line = line;
}

static void lox_print_trace(void) {
  for (int i = lox_frame_count - 1; i >= 0; i--) {
    LoxFrame* frame = &lox_frames[i];
    if (frame->name == NULL)
      fprintf(stderr, "[line %d] in script\n", frame->line);
    else
      fprintf(stderr, "[line %d] in %s()\n", frame->line, frame->name);
  }
}

static void lox_error(int line, const char* message) LOXRT_NORETURN;
static void lox_error(int line, const char* message) {
  lox_set_line(line);
  fprintf(stderr, "%s\n", message);
  lox_print_trace();
  exit(70);
}

void lox_push_frame(ObjCFun* function, int line) {
  lox_set_line(line);
  if (lox_frame_count >= LOX_FRAMES_MAX) {
    lox_stack_overflow(line);
  }
  LoxFrame* frame = &lox_frames[lox_frame_count++];
  frame->name = function->name != NULL ? function->name->chars : NULL;
  frame->line = line;
  lox_call_depth++;
}

void lox_pop_frame(void) {
  if (lox_frame_count > 0)
    lox_frame_count--;
  if (lox_call_depth > 0)
    lox_call_depth--;
}

Value lox_add_slow(Value a, Value b, int line) {
  if (IS_STRING(a) && IS_STRING(b)) {
    ObjString* bs = AS_STRING(b);
    ObjString* as = AS_STRING(a);
    int length = as->length + bs->length;
    char* chars = ALLOCATE(char, length + 1);
    memcpy(chars, as->chars, as->length);
    memcpy(chars + as->length, bs->chars, bs->length);
    chars[length] = '\0';
    return OBJ_VAL(takeString(chars, length));
  }
  if (IS_NUMBER(a) && IS_NUMBER(b)) return NUMBER_VAL(AS_NUMBER(a) + AS_NUMBER(b));
  lox_error(line, "Operands must be two numbers or two strings.");
}

void lox_number_error(int line) {
  lox_error(line, "Operands must be numbers.");
}

void lox_operand_error(int line) {
  lox_error(line, "Operand must be a number.");
}

void lox_print(Value value) {
  printValue(value);
  printf("\n");
}

Value lox_undefined(const char* name, int line) {
  lox_set_line(line);
  fprintf(stderr, "Undefined variable '%s'.\n", name);
  lox_print_trace();
  exit(70);
}

void lox_arity(int line, int want, int got) {
  char message[64];
  snprintf(message, sizeof(message), "Expected %d arguments but got %d.", want,
           got);
  lox_error(line, message);
}

void lox_stack_overflow(int line) {
  lox_error(line, "Stack overflow.");
}

static Value clockNative(int argCount, Value* args) {
  (void)argCount;
  (void)args;
  return NUMBER_VAL((double)clock() / CLOCKS_PER_SEC);
}

Value lox_clock(void) {
  static Value cached;
  static bool initialized = false;
  if (!initialized) {
    cached = OBJ_VAL(newNative(clockNative));
    initialized = true;
  }
  return cached;
}

static void lox_undefined_property(int line, const char* name, int length)
    LOXRT_NORETURN;
static void lox_undefined_property(int line, const char* name, int length) {
  lox_set_line(line);
  fprintf(stderr, "Undefined property '%.*s'.\n", length, name);
  lox_print_trace();
  exit(70);
}

static Value lox_bind_method(Value receiver, Value method) {
  if (IS_CFUN(method)) {
    return OBJ_VAL(newBoundCFun(receiver, AS_CFUN(method)));
  }
  if (IS_CLOSURE(method)) {
    return OBJ_VAL(newBoundMethod(receiver, AS_CLOSURE(method)));
  }
  lox_error(0, "internal: method is not callable");
}

static Value lox_call_method(Value method, Value receiver, Value* args,
                             int argCount, int line) {
  if (IS_CFUN(method)) {
    ObjCFun* function = AS_CFUN(method);
    if (argCount != function->arity) {
      lox_arity(line, function->arity, argCount);
    }
    lox_push_frame(function, line);
    Value result = function->function(function, receiver, args, argCount, line);
    lox_pop_frame();
    return result;
  }
  if (IS_CLOSURE(method)) {
    ObjBoundMethod* bound = newBoundMethod(receiver, AS_CLOSURE(method));
    return lox_call_slow(OBJ_VAL(bound), args, argCount, line);
  }
  lox_error(line, "Can only call functions and classes.");
}

Value lox_call_slow(Value callee, Value* args, int argCount, int line) {
  if (IS_CFUN(callee)) {
    ObjCFun* function = AS_CFUN(callee);
    if (argCount != function->arity) {
      lox_arity(line, function->arity, argCount);
    }
    lox_push_frame(function, line);
    Value result = function->function(
        function, function->hasReceiver ? function->receiver : NIL_VAL, args,
        argCount, line);
    lox_pop_frame();
    return result;
  }
  if (IS_NATIVE(callee)) {
    return AS_NATIVE(callee)(argCount, args);
  }
  if (IS_CLASS(callee)) {
    ObjClass* klass = AS_CLASS(callee);
    ObjInstance* instance = newInstance(klass);
    ObjString* initKey = copyString("init", 4);
    Value initializer;
    if (tableGet(&klass->methods, initKey, &initializer)) {
      (void)lox_call_method(initializer, OBJ_VAL(instance), args, argCount,
                            line);
    } else if (argCount != 0) {
      lox_arity(line, 0, argCount);
    }
    return OBJ_VAL(instance);
  }
  lox_error(line, "Can only call functions and classes.");
}

Value lox_class(const char* name, int length) {
  return OBJ_VAL(newClass(copyString(name, length)));
}

void lox_inherit(Value subclass, Value superclass, int line) {
  if (!IS_CLASS(superclass)) {
    lox_error(line, "Superclass must be a class.");
  }
  tableAddAll(&AS_CLASS(superclass)->methods, &AS_CLASS(subclass)->methods);
}

void lox_method(Value klass, const char* name, int length, Value method) {
  tableSet(&AS_CLASS(klass)->methods, copyString(name, length), method);
}

Value lox_get_property(Value object, const char* name, int length, int line) {
  if (!IS_INSTANCE(object)) {
    lox_error(line, "Only instances have properties.");
  }
  ObjInstance* instance = AS_INSTANCE(object);
  ObjString* key = copyString(name, length);
  Value value;
  if (tableGet(&instance->fields, key, &value)) return value;
  if (!tableGet(&instance->klass->methods, key, &value)) {
    lox_undefined_property(line, name, length);
  }
  return lox_bind_method(object, value);
}

Value lox_set_property(Value object, const char* name, int length, Value value,
                       int line) {
  if (!IS_INSTANCE(object)) {
    lox_error(line, "Only instances have fields.");
  }
  tableSet(&AS_INSTANCE(object)->fields, copyString(name, length), value);
  return value;
}

Value lox_invoke(Value receiver, const char* name, int length, Value* args,
                 int argCount, int line) {
  if (!IS_INSTANCE(receiver)) {
    lox_error(line, "Only instances have methods.");
  }
  ObjInstance* instance = AS_INSTANCE(receiver);
  ObjString* key = copyString(name, length);
  Value value;
  if (tableGet(&instance->fields, key, &value)) {
    return lox_call_slow(value, args, argCount, line);
  }
  if (!tableGet(&instance->klass->methods, key, &value)) {
    lox_undefined_property(line, name, length);
  }
  return lox_call_method(value, receiver, args, argCount, line);
}

Value lox_super_get(Value receiver, Value superclass, const char* name,
                    int length, int line) {
  Value method;
  if (!tableGet(&AS_CLASS(superclass)->methods, copyString(name, length),
                &method)) {
    lox_undefined_property(line, name, length);
  }
  return lox_bind_method(receiver, method);
}

Value lox_super_invoke(Value receiver, Value superclass, const char* name,
                       int length, Value* args, int argCount, int line) {
  Value method;
  if (!tableGet(&AS_CLASS(superclass)->methods, copyString(name, length),
                &method)) {
    lox_undefined_property(line, name, length);
  }
  return lox_call_method(method, receiver, args, argCount, line);
}
