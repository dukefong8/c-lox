// Bytecode VM and runtime, a close port of clox's vm.c.

import std;
import os;
import .state;
import .syntax;
import .numbers;
import .gc;
import .compiler;

fn vm_reset_stack() {
    vm_stack_top = 0;
    vm_frame_count = 0;
    vm_open_upvalues = -1;
}

fn vm_init() {
    vm_reset_stack();
    let name = copy_string("clock");
    clock_name_id = name;
    init_name_id = copy_string("init");
    global_define(name, Value.Native { id: 0 });
}

fn vm_push(v: Value) {
    vm_stack[vm_stack_top] = v;
    vm_stack_top += 1;
}

fn vm_pop() -> Value {
    vm_stack_top -= 1;
    return vm_stack[vm_stack_top];
}

fn vm_peek(distance: i32) -> Value {
    return vm_stack[vm_stack_top - 1 - distance];
}

fn is_num(v: Value) -> bool {
    match v {
        Num x => { return true; },
        _ => { return false; },
    }
}

fn as_num(v: Value) -> f64 {
    match v {
        Num x => { return x.n; },
        _ => { return 0.0; },
    }
}

fn is_str(v: Value) -> bool {
    match v {
        Str x => { return true; },
        _ => { return false; },
    }
}

fn as_str_id(v: Value) -> i32 {
    match v {
        Str x => { return x.id; },
        _ => { return -1; },
    }
}

fn is_fun(v: Value) -> bool {
    match v {
        Fun x => { return true; },
        _ => { return false; },
    }
}

fn as_fun_id(v: Value) -> i32 {
    match v {
        Fun x => { return x.id; },
        _ => { return -1; },
    }
}

fn vm_fail(message: const u8[:]) -> bool {
    write_stderr(message);
    write_stderr("\n");
    var i = vm_frame_count - 1;
    while i >= 0 {
        let fid = closures.items[call_frames[i].closure].fun;
        let line = code_line(fid, call_frames[i].ip - 1);
        var buf: u8[>..] = [];
        format(buf, "[line ", line, "] in ");
        let name = funs[fid].name;
        if name < 0 {
            buf.append("script\n");
        } else {
            format(buf, string_bytes(name), "()\n");
        }
        write_stderr(buf);
        i -= 1;
    }
    vm_reset_stack();
    return false;
}

fn vm_fail_undefined(name_id: i32) -> bool {
    var buf: u8[>..] = [];
    format(buf, "Undefined variable '", string_bytes(name_id), "'.");
    return vm_fail(buf);
}

fn vm_fail_arity(want: i32, got: i32) -> bool {
    var buf: u8[>..] = [];
    format(buf, "Expected ", want, " arguments but got ", got, ".");
    return vm_fail(buf);
}

fn vm_fail_property(name_id: i32) -> bool {
    var buf: u8[>..] = [];
    format(buf, "Undefined property '", string_bytes(name_id), "'.");
    return vm_fail(buf);
}

fn print_function_name(fid: i32) {
    let name = funs[fid].name;
    if name < 0 {
        write_stdout("<script>");
    } else {
        write_stdout("<fn ");
        write_stdout(string_bytes(name));
        write_stdout(">");
    }
}

fn print_value(v: Value) {
    match v {
        Nil => { write_stdout("nil"); },
        Bool b => {
            if b.b { write_stdout("true"); } else { write_stdout("false"); }
        },
        Num n => {
            var buf: u8[>..] = [];
            format_g(buf, n.n);
            write_stdout(buf);
        },
        Str s => { write_stdout(string_bytes(s.id)); },
        Fun f => { print_function_name(f.id); },
        Closure c => { print_function_name(closures.items[c.id].fun); },
        Native n => { write_stdout("<native fn>"); },
        Class c => { write_stdout(string_bytes(classes.items[c.id].name)); },
        Instance i => {
            let k = instances.items[i.id].klass;
            if k >= 0 && k < classes.items.len {
                write_stdout(string_bytes(classes.items[k].name));
            }
            write_stdout(" instance");
        },
        BoundMethod b => {
            let cid = bound_methods.items[b.id].method;
            if cid >= 0 && cid < closures.items.len {
                print_function_name(closures.items[cid].fun);
            } else {
                write_stdout("<fn ?>");
            }
        },
    }
}

// --- objects and upvalues ------------------------------------------------

fn capture_upvalue(location: i32) -> i32 {
    var prev = -1;
    var u = vm_open_upvalues;
    while u != -1 && upvalues.items[u].location > location {
        prev = u;
        u = upvalues.items[u].next;
    }
    if u != -1 && upvalues.items[u].location == location {
        return u;
    }
    let id = upvalues.alloc_index(Upvalue {
        location: location,
        closed: Value.Nil,
        next: u,
        is_open: true,
        alive: true,
        marked: false,
    }) as i32;
    if prev == -1 {
        vm_open_upvalues = id;
    } else {
        upvalues.items[prev].next = id;
    }
    return id;
}

fn close_upvalues(last: i32) {
    while vm_open_upvalues != -1 && upvalues.items[vm_open_upvalues].location >= last {
        let id = vm_open_upvalues;
        let loc = upvalues.items[id].location;
        upvalues.items[id].closed = vm_stack[loc];
        upvalues.items[id].is_open = false;
        vm_open_upvalues = upvalues.items[id].next;
    }
}

fn read_upvalue(id: i32) -> Value {
    if upvalues.items[id].is_open {
        return vm_stack[upvalues.items[id].location];
    }
    return upvalues.items[id].closed;
}

fn write_upvalue(id: i32, v: Value) {
    if upvalues.items[id].is_open {
        vm_stack[upvalues.items[id].location] = v;
    } else {
        upvalues.items[id].closed = v;
    }
}

// --- calls ---------------------------------------------------------------

fn call_closure(cid: i32, arg_count: i32) -> bool {
    let fid = closures.items[cid].fun;
    let want = funs[fid].arity;
    if arg_count != want {
        return vm_fail_arity(want, arg_count);
    }
    if vm_frame_count == 64 {
        return vm_fail("Stack overflow.");
    }
    let frame .= call_frames[vm_frame_count];
    frame.closure = cid;
    frame.ip = 0;
    frame.slots = vm_stack_top - arg_count - 1;
    vm_frame_count += 1;
    return true;
}

fn method_closure_id(v: Value) -> i32 {
    match v {
        Closure c => { return c.id; },
        _ => { return -1; },
    }
}

inline fn lookup_method_closure(class_id: i32, name_id: i32) -> i32 {
    if class_id < 0 || class_id >= classes.items.len { return -1; }
    let e = table_find(classes.items[class_id].methods, name_id);
    if e == -1 { return -1; }
    return method_closure_id(table_entries.items[e].value);
}

inline fn invoke_from_class(class_id: i32, name_id: i32, arg_count: i32) -> bool {
    let cid = lookup_method_closure(class_id, name_id);
    if cid < 0 {
        return vm_fail_property(name_id);
    }
    return call_closure(cid, arg_count);
}

inline fn invoke(name_id: i32, arg_count: i32) -> bool {
    let receiver_slot = vm_stack_top - 1 - arg_count;
    let receiver = vm_stack[receiver_slot];
    match receiver {
        Instance inst => {
            let field_e = table_find(instances.items[inst.id].fields, name_id);
            if field_e != -1 {
                let value = table_entries.items[field_e].value;
                vm_stack[receiver_slot] = value;
                return call_value(value, arg_count);
            }
            return invoke_from_class(instances.items[inst.id].klass, name_id, arg_count);
        },
        _ => {
            return vm_fail("Only instances have methods.");
        },
    }
}

fn call_value(callee: Value, arg_count: i32) -> bool {
    match callee {
        Closure c => {
            return call_closure(c.id, arg_count);
        },
        BoundMethod b => {
            let bm = bound_methods.items[b.id];
            vm_stack[vm_stack_top - 1 - arg_count] = bm.receiver;
            return call_closure(bm.method, arg_count);
        },
        Class k => {
            let inst_id = new_instance(k.id);
            vm_stack[vm_stack_top - 1 - arg_count] = Value.Instance { id: inst_id };
            let e = table_find(classes.items[k.id].methods, init_name_id);
            if e != -1 {
                let cid = method_closure_id(table_entries.items[e].value);
                return call_closure(cid, arg_count);
            }
            if arg_count != 0 {
                return vm_fail_arity(0, arg_count);
            }
            return true;
        },
        Native n => {
            let result = Value.Num { n: clock() };
            vm_stack_top -= arg_count + 1;
            vm_push(result);
            return true;
        },
        _ => {
            return vm_fail("Can only call functions and classes.");
        },
    }
}

// --- interpreter loop ----------------------------------------------------

// Make cached loop state visible to GC roots before an allocating point.
fn vm_sync_gc(fi: i32, top: i32, ip: i32) {
    vm_stack_top = top;
    if fi >= 0 && fi < vm_frame_count {
        call_frames[fi].ip = ip;
    }
}

fn run_vm() -> bool {
    var fi = vm_frame_count - 1;
    var fid = closures.items[call_frames[fi].closure].fun;
    var code = func_code_slice(fid);
    var cbase = funs[fid].const_start;
    var ip = call_frames[fi].ip;
    var base = call_frames[fi].slots;
    var top = vm_stack_top;

    loop {
        let op = code[ip];
        ip += 1;

        match op {
            Constant c => {
                let idx = c.idx as i32;
                vm_stack[top] = const_values[cbase + idx];
                top += 1;
            },
            Nil => {
                vm_stack[top] = Value.Nil;
                top += 1;
            },
            True => {
                vm_stack[top] = Value.Bool { b: true };
                top += 1;
            },
            False => {
                vm_stack[top] = Value.Bool { b: false };
                top += 1;
            },
            Pop => {
                top -= 1;
            },
            GetLocal s => {
                let slot = s.slot as i32;
                vm_stack[top] = vm_stack[base + slot];
                top += 1;
            },
            SetLocal s => {
                let slot = s.slot as i32;
                vm_stack[base + slot] = vm_stack[top - 1];
            },
            GetGlobal g => {
                let idx = g.idx as i32;
                let name_id = as_str_id(const_values[cbase + idx]);
                if name_id < 0 || name_id >= globals.len {
                    call_frames[fi].ip = ip;
                    return vm_fail_undefined(name_id);
                }
                let slot = globals[name_id];
                if !slot.defined {
                    call_frames[fi].ip = ip;
                    return vm_fail_undefined(name_id);
                }
                vm_stack[top] = slot.value;
                top += 1;
            },
            DefineGlobal g => {
                let idx = g.idx as i32;
                let name_id = as_str_id(const_values[cbase + idx]);
                global_define(name_id, vm_stack[top - 1]);
                top -= 1;
            },
            SetGlobal g => {
                let idx = g.idx as i32;
                let name_id = as_str_id(const_values[cbase + idx]);
                if name_id < 0 || name_id >= globals.len {
                    call_frames[fi].ip = ip;
                    return vm_fail_undefined(name_id);
                }
                if !globals[name_id].defined {
                    call_frames[fi].ip = ip;
                    return vm_fail_undefined(name_id);
                }
                globals[name_id].value = vm_stack[top - 1];
            },
            GetUpvalue u => {
                let slot = u.slot as i32;
                let cid = call_frames[fi].closure;
                let upid = closure_upvalues.items[closures.items[cid].upvalue_start + slot];
                vm_stack[top] = read_upvalue(upid);
                top += 1;
            },
            SetUpvalue u => {
                let slot = u.slot as i32;
                let cid = call_frames[fi].closure;
                let upid = closure_upvalues.items[closures.items[cid].upvalue_start + slot];
                write_upvalue(upid, vm_stack[top - 1]);
            },
            GetProperty gp => {
                let idx = gp.idx as i32;
                let name_id = as_str_id(const_values[cbase + idx]);
                let receiver = vm_stack[top - 1];
                match receiver {
                    Instance inst => {
                        let field_e = table_find(instances.items[inst.id].fields, name_id);
                        if field_e != -1 {
                            vm_stack[top - 1] = table_entries.items[field_e].value;
                        } else {
                            let cid = lookup_method_closure(instances.items[inst.id].klass, name_id);
                            if cid < 0 {
                                call_frames[fi].ip = ip;
                                return vm_fail_property(name_id);
                            }
                            vm_sync_gc(fi, top, ip);
                            let bid = new_bound_method(vm_stack[top - 1], cid);
                            vm_stack[top - 1] = Value.BoundMethod { id: bid };
                        }
                    },
                    _ => {
                        call_frames[fi].ip = ip;
                        return vm_fail("Only instances have properties.");
                    },
                }
            },
            SetProperty sp => {
                let idx = sp.idx as i32;
                let name_id = as_str_id(const_values[cbase + idx]);
                let receiver = vm_stack[top - 2];
                match receiver {
                    Instance inst => {
                        let value = vm_stack[top - 1];
                        instances.items[inst.id].fields =
                            table_set(instances.items[inst.id].fields, name_id, value);
                        vm_stack[top - 2] = value;
                        top -= 1;
                    },
                    _ => {
                        call_frames[fi].ip = ip;
                        return vm_fail("Only instances have fields.");
                    },
                }
            },
            GetSuper gs => {
                let idx = gs.idx as i32;
                let name_id = as_str_id(const_values[cbase + idx]);
                let superclass = vm_stack[top - 1];
                match superclass {
                    Class sc => {
                        let cid = lookup_method_closure(sc.id, name_id);
                        if cid < 0 {
                            call_frames[fi].ip = ip;
                            return vm_fail_property(name_id);
                        }
                        top -= 1;
                        vm_sync_gc(fi, top, ip);
                        let bid = new_bound_method(vm_stack[top - 1], cid);
                        vm_stack[top - 1] = Value.BoundMethod { id: bid };
                    },
                    _ => {
                        call_frames[fi].ip = ip;
                        return vm_fail("Superclass must be a class.");
                    },
                }
            },
            Class c => {
                let idx = c.idx as i32;
                let name_id = as_str_id(const_values[cbase + idx]);
                vm_sync_gc(fi, top, ip);
                let cid = new_class(name_id);
                vm_stack[top] = Value.Class { id: cid };
                top += 1;
            },
            Inherit => {
                let superclass = vm_stack[top - 2];
                let subclass = vm_stack[top - 1];
                match superclass {
                    Class sc => {
                        match subclass {
                            Class sub => {
                                classes.items[sub.id].methods = table_add_all(
                                    classes.items[sc.id].methods,
                                    classes.items[sub.id].methods);
                                top -= 1;
                            },
                            _ => {
                                call_frames[fi].ip = ip;
                                return vm_fail("Superclass must be a class.");
                            },
                        }
                    },
                    _ => {
                        call_frames[fi].ip = ip;
                        return vm_fail("Superclass must be a class.");
                    },
                }
            },
            Method m => {
                let idx = m.idx as i32;
                let name_id = as_str_id(const_values[cbase + idx]);
                let method_val = vm_stack[top - 1];
                let klass = vm_stack[top - 2];
                match klass {
                    Class cl => {
                        classes.items[cl.id].methods =
                            table_set(classes.items[cl.id].methods, name_id, method_val);
                        top -= 1;
                    },
                    _ => {
                        call_frames[fi].ip = ip;
                        return vm_fail("Only classes have methods.");
                    },
                }
            },
            Invoke inv => {
                let idx = inv.idx as i32;
                let name_id = as_str_id(const_values[cbase + idx]);
                let arg_count = inv.arg_count as i32;
                vm_sync_gc(fi, top, ip);
                if !invoke(name_id, arg_count) {
                    return false;
                }
                fi = vm_frame_count - 1;
                fid = closures.items[call_frames[fi].closure].fun;
                code = func_code_slice(fid);
                cbase = funs[fid].const_start;
                ip = call_frames[fi].ip;
                base = call_frames[fi].slots;
                top = vm_stack_top;
            },
            SuperInvoke si => {
                let idx = si.idx as i32;
                let name_id = as_str_id(const_values[cbase + idx]);
                let arg_count = si.arg_count as i32;
                let superclass = vm_stack[top - 1];
                match superclass {
                    Class sc => {
                        top -= 1;
                        vm_sync_gc(fi, top, ip);
                        if !invoke_from_class(sc.id, name_id, arg_count) {
                            return false;
                        }
                        fi = vm_frame_count - 1;
                        fid = closures.items[call_frames[fi].closure].fun;
                        code = func_code_slice(fid);
                        cbase = funs[fid].const_start;
                        ip = call_frames[fi].ip;
                        base = call_frames[fi].slots;
                        top = vm_stack_top;
                    },
                    _ => {
                        call_frames[fi].ip = ip;
                        return vm_fail("Superclass must be a class.");
                    },
                }
            },
            Equal => {
                let b = vm_stack[top - 1];
                let a = vm_stack[top - 2];
                top -= 2;
                vm_stack[top] = Value.Bool { b: values_equal(a, b) };
                top += 1;
            },
            Greater => {
                let bv = vm_stack[top - 1];
                let av = vm_stack[top - 2];
                match bv {
                    Num bn => {
                        match av {
                            Num an => {
                                top -= 2;
                                vm_stack[top] = Value.Bool { b: an.n > bn.n };
                                top += 1;
                            },
                            _ => {
                                call_frames[fi].ip = ip;
                                return vm_fail("Operands must be numbers.");
                            },
                        }
                    },
                    _ => {
                        call_frames[fi].ip = ip;
                        return vm_fail("Operands must be numbers.");
                    },
                }
            },
            Less => {
                let bv = vm_stack[top - 1];
                let av = vm_stack[top - 2];
                match bv {
                    Num bn => {
                        match av {
                            Num an => {
                                top -= 2;
                                vm_stack[top] = Value.Bool { b: an.n < bn.n };
                                top += 1;
                            },
                            _ => {
                                call_frames[fi].ip = ip;
                                return vm_fail("Operands must be numbers.");
                            },
                        }
                    },
                    _ => {
                        call_frames[fi].ip = ip;
                        return vm_fail("Operands must be numbers.");
                    },
                }
            },
            Add => {
                let bv = vm_stack[top - 1];
                let av = vm_stack[top - 2];
                match bv {
                    Str bs => {
                        match av {
                            Str asv => {
                                // Keep operands rooted on the stack while
                                // concat_strings may trigger a collection.
                                vm_sync_gc(fi, top, ip);
                                let r = concat_strings(asv.id, bs.id);
                                top -= 2;
                                vm_stack[top] = Value.Str { id: r };
                                top += 1;
                            },
                            _ => {
                                call_frames[fi].ip = ip;
                                return vm_fail("Operands must be two numbers or two strings.");
                            },
                        }
                    },
                    Num bn => {
                        match av {
                            Num an => {
                                top -= 2;
                                vm_stack[top] = Value.Num { n: an.n + bn.n };
                                top += 1;
                            },
                            _ => {
                                call_frames[fi].ip = ip;
                                return vm_fail("Operands must be two numbers or two strings.");
                            },
                        }
                    },
                    _ => {
                        call_frames[fi].ip = ip;
                        return vm_fail("Operands must be two numbers or two strings.");
                    },
                }
            },
            Subtract => {
                let bv = vm_stack[top - 1];
                let av = vm_stack[top - 2];
                match bv {
                    Num bn => {
                        match av {
                            Num an => {
                                top -= 2;
                                vm_stack[top] = Value.Num { n: an.n - bn.n };
                                top += 1;
                            },
                            _ => {
                                call_frames[fi].ip = ip;
                                return vm_fail("Operands must be numbers.");
                            },
                        }
                    },
                    _ => {
                        call_frames[fi].ip = ip;
                        return vm_fail("Operands must be numbers.");
                    },
                }
            },
            Multiply => {
                let bv = vm_stack[top - 1];
                let av = vm_stack[top - 2];
                match bv {
                    Num bn => {
                        match av {
                            Num an => {
                                top -= 2;
                                vm_stack[top] = Value.Num { n: an.n * bn.n };
                                top += 1;
                            },
                            _ => {
                                call_frames[fi].ip = ip;
                                return vm_fail("Operands must be numbers.");
                            },
                        }
                    },
                    _ => {
                        call_frames[fi].ip = ip;
                        return vm_fail("Operands must be numbers.");
                    },
                }
            },
            Divide => {
                let bv = vm_stack[top - 1];
                let av = vm_stack[top - 2];
                match bv {
                    Num bn => {
                        match av {
                            Num an => {
                                top -= 2;
                                vm_stack[top] = Value.Num { n: an.n / bn.n };
                                top += 1;
                            },
                            _ => {
                                call_frames[fi].ip = ip;
                                return vm_fail("Operands must be numbers.");
                            },
                        }
                    },
                    _ => {
                        call_frames[fi].ip = ip;
                        return vm_fail("Operands must be numbers.");
                    },
                }
            },
            Not => {
                let v = vm_stack[top - 1];
                top -= 1;
                vm_stack[top] = Value.Bool { b: value_falsey(v) };
                top += 1;
            },
            Negate => {
                let v = vm_stack[top - 1];
                match v {
                    Num n => {
                        top -= 1;
                        vm_stack[top] = Value.Num { n: -n.n };
                        top += 1;
                    },
                    _ => {
                        call_frames[fi].ip = ip;
                        return vm_fail("Operand must be a number.");
                    },
                }
            },
            Print => {
                let v = vm_stack[top - 1];
                top -= 1;
                print_value(v);
                write_stdout("\n");
            },
            Jump j => {
                ip += j.offset;
            },
            JumpIfFalse j => {
                if value_falsey(vm_stack[top - 1]) {
                    ip += j.offset;
                }
            },
            Loop l => {
                ip -= l.offset;
            },
            Call c => {
                let arg_count = c.arg_count as i32;
                vm_sync_gc(fi, top, ip);
                let callee = vm_stack[top - 1 - arg_count];
                if !call_value(callee, arg_count) {
                    return false;
                }
                fi = vm_frame_count - 1;
                fid = closures.items[call_frames[fi].closure].fun;
                code = func_code_slice(fid);
                cbase = funs[fid].const_start;
                ip = call_frames[fi].ip;
                base = call_frames[fi].slots;
                top = vm_stack_top;
            },
            Closure cl => {
                let idx = cl.idx as i32;
                let fun_id = as_fun_id(const_values[cbase + idx]);
                vm_sync_gc(fi, top, ip);
                let cid = new_closure(fun_id);
                vm_stack[top] = Value.Closure { id: cid };
                top += 1;
                let upc = funs[fun_id].upvalue_count;
                let dstart = funs[fun_id].upvalue_desc_start;
                let encl_cid = call_frames[fi].closure;
                let cstart = closures.items[cid].upvalue_start;
                var i = 0;
                while i < upc {
                    let d = upvalue_descs[dstart + i];
                    let index = d.index as i32;
                    if d.is_local {
                        let upid = capture_upvalue(base + index);
                        closure_upvalues.items[cstart + i] = upid;
                    } else {
                        let es = closures.items[encl_cid].upvalue_start;
                        closure_upvalues.items[cstart + i] = closure_upvalues.items[es + index];
                    }
                    i += 1;
                }
            },
            CloseUpvalue => {
                close_upvalues(top - 1);
                top -= 1;
            },
            Return => {
                let result = vm_stack[top - 1];
                top -= 1;
                close_upvalues(call_frames[fi].slots);
                vm_frame_count -= 1;
                if vm_frame_count == 0 {
                    top -= 1;
                    vm_stack_top = top;
                    return true;
                }
                let slots = call_frames[fi].slots;
                top = slots;
                vm_stack[top] = result;
                top += 1;
                fi = vm_frame_count - 1;
                fid = closures.items[call_frames[fi].closure].fun;
                code = func_code_slice(fid);
                cbase = funs[fid].const_start;
                ip = call_frames[fi].ip;
                base = call_frames[fi].slots;
            },
        }
    }
    return false;
}
fn interpret(source: const u8[:]) -> i32 {
    let base = source_store.len;
    source_store.append(source);
    let fid = compile_source(base, source.len);
    source_store.clear();
    if fid < 0 { return 65; }
    vm_stack_top = 0;
    let cid = new_closure(fid);
    vm_push(Value.Closure { id: cid });
    if !call_closure(cid, 0) { return 70; }
    if !run_vm() { return 70; }
    return 0;
}

fn vm_release_file() {
    vm_reset_stack();
    vm_stack_top = 0;
    vm_frame_count = 0;
    vm_open_upvalues = -1;
    funs.clear();
    const_pages.clear();
    code_page_bytes.clear();
    code_page_lines.clear();
    code_page_count = 0;
    page_dirs.clear();
    code_bytes.clear();
    code_lines.clear();
    code_ops.clear();
    code_instr_lines.clear();
    upvalue_descs.clear();
    decode_map.clear();
    const_values.clear();
    closures.release_all() { };
    closure_upvalues.recycle_all();
    upvalues.release_all() { };
    heap_reset();
    source_store.clear();
    clock_name_id = -1;
    init_name_id = -1;
    gc_reset();
}
