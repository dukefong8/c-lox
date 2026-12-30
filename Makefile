EXE = main
GOOSE ?= goose
GOOSE_BIN := goose/lox
TEST_DIR ?= ../craftinginterpreters/test

SRCS := $(shell find . -name '*.c')
HDRS := $(shell find . -name '*.h')

WARN = -Wall -Wextra -Wno-unused-parameter -Wno-unused-function 
SANZ = # -fsanitize=undefined

# Clang-only: print just one frame of macro expansion context on errors.
CLANG_MACRO_FLAGS := $(shell $(CC) --version 2>/dev/null | grep -qi clang && echo -fmacro-backtrace-limit=1)

CPPFLAGS += -I. -I../ModernC/include
CFLAGS += $(WARN) $(SANZ) -g3 -fno-omit-frame-pointer $(CLANG_MACRO_FLAGS)
LDFLAGS += $(SANZ)

.PHONY: all
all: $(EXE)

.PHONY: goose
goose: $(GOOSE_BIN)

$(GOOSE_BIN): $(wildcard goose/*.goose)
	$(GOOSE) build goose/main.goose -o $@ --cc $(CC)

.PHONY: test
test: $(EXE) $(GOOSE_BIN)
	python3 run_lox_suite.py --test-dir $(TEST_DIR) $(EXE) $(GOOSE_BIN)

.PHONY: test-c
test-c: $(EXE)
	python3 run_lox_suite.py --test-dir $(TEST_DIR) $(EXE)

.PHONY: test-goose
test-goose: $(GOOSE_BIN)
	python3 run_lox_suite.py --test-dir $(TEST_DIR) $(GOOSE_BIN)

.PHONY: clean
clean:
	rm -rf $(EXE) $(GOOSE_BIN) build

.PHONY: watch
watch:
	find -name '*.c' -o -name '*.h' | entr -cc clang $(WARN) -fsyntax-only -ferror-limit=1 -fmacro-backtrace-limit=1 /_

$(EXE): $(SRCS) $(HDRS)
	$(CC) $(CPPFLAGS) $(CFLAGS) $(SRCS) -o $@ $(LDFLAGS)
