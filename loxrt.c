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

void lox_init(void) {
  initVM();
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
}

Value lox_string(const char* chars, int length) {
  return OBJ_VAL(copyString(chars, length));
}

static void lox_error(int line, const char* message) LOXRT_NORETURN;
static void lox_error(int line, const char* message) {
  fprintf(stderr, "%s\n[line %d] in script\n", message, line);
  exit(70);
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
  fprintf(stderr, "Undefined variable '%s'.\n[line %d] in script\n", name, line);
  exit(70);
}

void lox_arity(int line, int want, int got) {
  char message[64];
  snprintf(message, sizeof(message), "Expected %d arguments but got %d.", want,
           got);
  lox_error(line, message);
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

Value lox_call_slow(Value callee, Value* args, int argCount, int line) {
  if (IS_NATIVE(callee)) {
    return AS_NATIVE(callee)(argCount, args);
  }
  lox_error(line, "Can only call functions and classes.");
}
