// Mark-sweep collector for the VM's GC-managed stores: strings (slots and
// byte runs), closures (slots and upvalue-id runs), upvalues, classes,
// instances, bound methods, and the property/method table entries they own.
//
// Collections are triggered only at runtime allocation points: closures,
// strings, classes, instances, and bound methods. Compile-time interning in
// copy_string never triggers a collection.
//
// Linear pool handles do not fit GC objects. A GC object is reachable through
// several values at once (stack temporaries, globals, closure upvalue runs,
// closed upvalues), its liveness is discovered by tracing, not by lexical
// ownership, and a Value stores only an index, not a handle. Linear handles
// must be consumed once on every lexical path and cannot live in Value enums
// or shared arrays, so we use the pools' non-linear alloc_index/free and
// alloc_slice/free_slice operations and sweep by reachability.

import std;
import slot_pool;
import slice_pool;
import .state;

// GC-managed string storage, interning, and dense script-global slots.

struct StringObj {
    off: i64 = 0,
    len: i64 = 0,
    hash: u64 = 0,
    next: i32 = -1,
    alive: bool = false,
    marked: bool = false,
}


var str_bytes = slice_pool<u8> {};
var strs = slot_pool<StringObj> {};
var intern_buckets: i32[>..] = [];
var intern_count: i64 = 0;
// One slot keeps the value and defined bit together: one array index and
// one cache line per global access.
struct GlobalSlot {
    value: Value = Value.Nil,
    defined: bool = false,
}
var globals: GlobalSlot[>..] = [];

// --- strings -------------------------------------------------------------

fn bytes_at(off: i64, len: i64) -> const u8[:] {
    return str_bytes.items[off..off + len];
}

fn string_bytes(id: i32) -> const u8[:] {
    if id < 0 { return ""; }
    let o = strs.items[id];
    return bytes_at(o.off, o.len);
}

fn intern_find(s: const u8[:], h: u64) -> i32 {
    if intern_buckets.len == 0 { return -1; }
    let mask = intern_buckets.len - 1;
    var id = intern_buckets[(h & (mask as u64)) as i64];
    while id != -1 {
        let o = strs.items[id];
        if o.alive && o.hash == h && o.len == s.len {
            var same = true;
            var i: i64 = 0;
            while i < s.len {
                if str_bytes.items[o.off + i] != s[i] { same = false; break; }
                i += 1;
            }
            if same { return id; }
        }
        id = o.next;
    }
    return -1;
}

fn intern_rehash(cap: i64) {
    if cap <= intern_buckets.len { return; }
    while intern_buckets.len < cap { intern_buckets.push(-1); }
    var i: i64 = 0;
    while i < intern_buckets.len {
        intern_buckets[i] = -1;
        i += 1;
    }
    intern_count = 0;
    if intern_buckets.len == 0 { return; }
    let mask = intern_buckets.len - 1;
    i = 0;
    while i < strs.items.len {
        let o = strs.items[i];
        if o.alive {
            let b = (o.hash & (mask as u64)) as i64;
            strs.items[i].next = intern_buckets[b];
            intern_buckets[b] = i as i32;
            intern_count += 1;
        }
        i += 1;
    }
}

fn intern_rebuild() {
    var i: i64 = 0;
    while i < intern_buckets.len {
        intern_buckets[i] = -1;
        i += 1;
    }
    intern_count = 0;
    if intern_buckets.len == 0 { return; }
    let mask = intern_buckets.len - 1;
    i = 0;
    while i < strs.items.len {
        let o = strs.items[i];
        if o.alive {
            let b = (o.hash & (mask as u64)) as i64;
            strs.items[i].next = intern_buckets[b];
            intern_buckets[b] = i as i32;
            intern_count += 1;
        }
        i += 1;
    }
}

fn intern_maybe_grow() {
    if intern_buckets.len == 0 {
        intern_rehash(16);
    } else if (intern_count + 1) * 4 > intern_buckets.len * 3 {
        intern_rehash(intern_buckets.len * 2);
    }
}

fn intern_string(off: i64, len: i64, h: u64) -> i32 {
    intern_maybe_grow();
    let id = strs.alloc_index(StringObj {
        off: off,
        len: len,
        hash: h,
        next: -1,
        alive: true,
        marked: false,
    }) as i32;
    let mask = intern_buckets.len - 1;
    let b = (h & (mask as u64)) as i64;
    strs.items[id].next = intern_buckets[b];
    intern_buckets[b] = id;
    intern_count += 1;
    return id;
}

// Compile-time interning and initialization: never triggers a collection.
fn copy_string(chars: const u8[:]) -> i32 {
    let h = hash(chars);
    let found = intern_find(chars, h);
    if found >= 0 { return found; }
    let n = chars.len;
    var off: i64 = 0;
    if n > 0 {
        let run = str_bytes.alloc_slice(n);
        for i in n { run[i] = chars[i]; }
        off = str_bytes.items.range_index(run);
    }
    return intern_string(off, n, h);
}

// --- global slots --------------------------------------------------------

fn global_define(name_id: i32, v: Value) {
    while globals.len <= name_id {
        globals.push(GlobalSlot { .. });
    }
    globals[name_id] = GlobalSlot { value: v, defined: true };
}


fn heap_reset() {
    table_cache_clear();
    strs.release_all() { };
    intern_buckets.clear();
    intern_count = 0;
    str_bytes.recycle_all();
    str_bytes.trim();
    globals.clear();
    classes.release_all() { };
    instances.release_all() { };
    bound_methods.release_all() { };
    table_entries.release_all() { };
}

// --- object property and method tables ----------------------------------

// Direct-mapped cache for property and method lookups. Tables only change
// through table_set/table_add_all/table_free and GC sweep, which clear it.
const TABLE_CACHE_SIZE = 1024;

var table_cache_gen: i64[TABLE_CACHE_SIZE] = [0; TABLE_CACHE_SIZE];
var table_cache_head: i32[TABLE_CACHE_SIZE] = [-1; TABLE_CACHE_SIZE];
var table_cache_key: i32[TABLE_CACHE_SIZE] = [0; TABLE_CACHE_SIZE];
var table_cache_entry: i32[TABLE_CACHE_SIZE] = [-1; TABLE_CACHE_SIZE];
var table_cache_epoch: i64 = 1;

inline fn table_cache_clear() {
    table_cache_epoch += 1;
}

inline fn table_cache_slot(head: i32, key: i32) -> i32 {
    return (((head as i64) * 1000003 + (key as i64) * 9176) & (TABLE_CACHE_SIZE - 1)) as i32;
}

inline fn table_find(head: i32, key: i32) -> i32 {
    if head == -1 { return -1; }
    if table_entries.items[head].key == key { return head; }
    let second = table_entries.items[head].next;
    if second == -1 { return -1; }
    if table_entries.items[second].key == key { return second; }
    let third = table_entries.items[second].next;
    if third == -1 { return -1; }
    if table_entries.items[third].key == key { return third; }
    if table_entries.items[third].next == -1 { return -1; }
    return table_find_cached(head, key);
}

fn table_find_cached(head: i32, key: i32) -> i32 {
    let slot = ((((head as i64) << 7) ^ ((key as i64) * 2654435761)) & (TABLE_CACHE_SIZE - 1)) as i32;
    if table_cache_gen[slot] == table_cache_epoch &&
       table_cache_head[slot] == head && table_cache_key[slot] == key {
        return table_cache_entry[slot];
    }
    var e = head;
    while e != -1 {
        if table_entries.items[e].key == key {
            table_cache_gen[slot] = table_cache_epoch;
            table_cache_head[slot] = head;
            table_cache_key[slot] = key;
            table_cache_entry[slot] = e;
            return e;
        }
        e = table_entries.items[e].next;
    }
    table_cache_gen[slot] = table_cache_epoch;
    table_cache_head[slot] = head;
    table_cache_key[slot] = key;
    table_cache_entry[slot] = -1;
    return -1;
}

fn table_set(head: i32, key: i32, value: Value) -> i32 {
    let found = table_find(head, key);
    if found != -1 {
        table_entries.items[found].value = value;
        return head;
    }
    let e = table_entries.alloc_index(TableEntry {
        key: key,
        value: value,
        next: head,
    }) as i32;
    table_cache_clear();
    gc_debt += 32;
    return e;
}

fn table_add_all(from_head: i32, to_head: i32) -> i32 {
    var result = to_head;
    var e = from_head;
    while e != -1 {
        let en = table_entries.items[e];
        result = table_set(result, en.key, en.value);
        e = en.next;
    }
    return result;
}

fn table_free(head: i32) {
    if head == -1 { return; }
    table_cache_clear();
    var e = head;
    while e != -1 {
        let next = table_entries.items[e].next;
        table_entries.items[e].key = -1;
        table_entries.items[e].value = Value.Nil;
        table_entries.items[e].next = -1;
        table_entries.free(e);
        e = next;
    }
}

// --- mark-sweep collector ------------------------------------------------

const GC_MIN_THRESHOLD: i64 = 262144;

var gc_debt: i64 = 0;
var gc_threshold: i64 = GC_MIN_THRESHOLD;
var gc_collections: i64 = 0;
var gc_closure_work: i32[>..] = [];
var gc_upvalue_work: i32[>..] = [];
var gc_class_work: i32[>..] = [];
var gc_instance_work: i32[>..] = [];
var gc_bound_work: i32[>..] = [];

fn gc_mark_string(id: i32) {
    if id < 0 || id >= strs.items.len { return; }
    if !strs.items[id].alive { return; }
    if strs.items[id].marked { return; }
    strs.items[id].marked = true;
}

fn gc_mark_closure(id: i32) {
    if id < 0 || id >= closures.items.len { return; }
    if !closures.items[id].alive { return; }
    if closures.items[id].marked { return; }
    closures.items[id].marked = true;
    gc_closure_work.push(id);
}

fn gc_mark_upvalue(id: i32) {
    if id < 0 || id >= upvalues.items.len { return; }
    if !upvalues.items[id].alive { return; }
    if upvalues.items[id].marked { return; }
    upvalues.items[id].marked = true;
    gc_upvalue_work.push(id);
}

fn gc_mark_class(id: i32) {
    if id < 0 || id >= classes.items.len { return; }
    if !classes.items[id].alive { return; }
    if classes.items[id].marked { return; }
    classes.items[id].marked = true;
    gc_class_work.push(id);
}

fn gc_mark_instance(id: i32) {
    if id < 0 || id >= instances.items.len { return; }
    if !instances.items[id].alive { return; }
    if instances.items[id].marked { return; }
    instances.items[id].marked = true;
    gc_instance_work.push(id);
}

fn gc_mark_bound_method(id: i32) {
    if id < 0 || id >= bound_methods.items.len { return; }
    if !bound_methods.items[id].alive { return; }
    if bound_methods.items[id].marked { return; }
    bound_methods.items[id].marked = true;
    gc_bound_work.push(id);
}

fn gc_mark_table(head: i32) {
    var e = head;
    while e != -1 {
        let en = table_entries.items[e];
        gc_mark_string(en.key);
        gc_mark_value(en.value);
        e = en.next;
    }
}

fn gc_mark_value(v: Value) {
    match v {
        Str s => { gc_mark_string(s.id); },
        Closure c => { gc_mark_closure(c.id); },
        Class c => { gc_mark_class(c.id); },
        Instance i => { gc_mark_instance(i.id); },
        BoundMethod b => { gc_mark_bound_method(b.id); },
        _ => {},
    }
}

// Drain closures and upvalues after the root scan; strings have no outgoing
// edges so marking them is immediate.
fn gc_drain_mark_work() {
    var ci: i64 = 0;
    var ui: i64 = 0;
    var cli: i64 = 0;
    var ii: i64 = 0;
    var bi: i64 = 0;
    loop {
        var progress = false;
        while ci < gc_closure_work.len {
            progress = true;
            let cid = gc_closure_work[ci] as i64;
            ci += 1;
            let c = closures.items[cid];
            var k: i32 = 0;
            while k < c.upvalue_count {
                let upid = closure_upvalues.items[(c.upvalue_start + k) as i64];
                gc_mark_upvalue(upid);
                k += 1;
            }
        }
        while ui < gc_upvalue_work.len {
            progress = true;
            let uid = gc_upvalue_work[ui] as i64;
            ui += 1;
            let uv = upvalues.items[uid];
            if uv.is_open {
                if uv.location >= 0 && uv.location < vm_stack.len {
                    gc_mark_value(vm_stack[uv.location as i64]);
                }
            } else {
                gc_mark_value(uv.closed);
            }
        }
        while cli < gc_class_work.len {
            progress = true;
            let cid = gc_class_work[cli] as i64;
            cli += 1;
            let c = classes.items[cid];
            gc_mark_string(c.name);
            gc_mark_table(c.methods);
        }
        while ii < gc_instance_work.len {
            progress = true;
            let iid = gc_instance_work[ii] as i64;
            ii += 1;
            let inst = instances.items[iid];
            gc_mark_class(inst.klass);
            gc_mark_table(inst.fields);
        }
        while bi < gc_bound_work.len {
            progress = true;
            let bid = gc_bound_work[bi] as i64;
            bi += 1;
            let b = bound_methods.items[bid];
            gc_mark_value(b.receiver);
            gc_mark_closure(b.method);
        }
        if !progress { break; }
    }
}

fn gc_sweep() -> i64 {
    table_cache_clear();
    var live_bytes: i64 = 0;

    var si: i64 = 0;
    while si < strs.items.len {
        if strs.items[si].alive {
            if strs.items[si].marked {
                strs.items[si].marked = false;
                live_bytes += strs.items[si].len + 64;
            } else {
                let off = strs.items[si].off;
                let len = strs.items[si].len;
                if len > 0 {
                    let sl = str_bytes.items[off..off + len];
                    str_bytes.free_slice(sl);
                }
                strs.free(si);
                strs.items[si].alive = false;
                strs.items[si].marked = false;
                strs.items[si].off = 0;
                strs.items[si].len = 0;
            }
        }
        si += 1;
    }
    intern_rebuild();

    var ci: i64 = 0;
    while ci < closures.items.len {
        if closures.items[ci].alive {
            if closures.items[ci].marked {
                closures.items[ci].marked = false;
                live_bytes += 64 + (closures.items[ci].upvalue_count as i64) * 4;
            } else {
                let start = closures.items[ci].upvalue_start as i64;
                let count = closures.items[ci].upvalue_count as i64;
                if count > 0 {
                    closure_upvalues.free_slice(closure_upvalues.items[start..start + count]);
                }
                closures.free(ci);
                closures.items[ci].alive = false;
                closures.items[ci].marked = false;
                closures.items[ci].upvalue_start = 0;
                closures.items[ci].upvalue_count = 0;
            }
        }
        ci += 1;
    }

    var ui: i64 = 0;
    while ui < upvalues.items.len {
        if upvalues.items[ui].alive {
            if upvalues.items[ui].marked {
                upvalues.items[ui].marked = false;
                live_bytes += 64;
            } else {
                upvalues.free(ui);
                upvalues.items[ui].alive = false;
                upvalues.items[ui].marked = false;
                upvalues.items[ui].closed = Value.Nil;
                upvalues.items[ui].next = -1;
                upvalues.items[ui].is_open = false;
            }
        }
        ui += 1;
    }

    var kli: i64 = 0;
    while kli < classes.items.len {
        if classes.items[kli].alive {
            if classes.items[kli].marked {
                classes.items[kli].marked = false;
                live_bytes += 64;
            } else {
                let methods = classes.items[kli].methods;
                table_free(methods);
                classes.free(kli);
                classes.items[kli].alive = false;
                classes.items[kli].marked = false;
                classes.items[kli].name = -1;
                classes.items[kli].methods = -1;
            }
        }
        kli += 1;
    }

    var ini: i64 = 0;
    while ini < instances.items.len {
        if instances.items[ini].alive {
            if instances.items[ini].marked {
                instances.items[ini].marked = false;
                live_bytes += 64;
            } else {
                let fields = instances.items[ini].fields;
                table_free(fields);
                instances.free(ini);
                instances.items[ini].alive = false;
                instances.items[ini].marked = false;
                instances.items[ini].klass = -1;
                instances.items[ini].fields = -1;
            }
        }
        ini += 1;
    }

    var bmi: i64 = 0;
    while bmi < bound_methods.items.len {
        if bound_methods.items[bmi].alive {
            if bound_methods.items[bmi].marked {
                bound_methods.items[bmi].marked = false;
                live_bytes += 64;
            } else {
                bound_methods.free(bmi);
                bound_methods.items[bmi].alive = false;
                bound_methods.items[bmi].marked = false;
                bound_methods.items[bmi].receiver = Value.Nil;
                bound_methods.items[bmi].method = -1;
            }
        }
        bmi += 1;
    }

    return live_bytes;
}

fn gc_collect() {
    gc_closure_work.clear();
    gc_upvalue_work.clear();
    gc_class_work.clear();
    gc_instance_work.clear();
    gc_bound_work.clear();

    // Function name strings.
    var fi: i64 = 0;
    while fi < funs.len {
        gc_mark_string(funs[fi].name);
        fi += 1;
    }

    // All compiled constants (string literals, identifiers, and closures if
    // any ever live in constants).
    var ki: i64 = 0;
    while ki < const_values.len {
        gc_mark_value(const_values[ki]);
        ki += 1;
    }

    // Globals: each defined slot's name string keeps its id stable, and its
    // value is a root.
    var gi: i64 = 0;
    while gi < globals.len {
        if globals[gi].defined {
            gc_mark_string(gi as i32);
            gc_mark_value(globals[gi].value);
        }
        gi += 1;
    }

    // The clock native's name indexes its global slot.
    gc_mark_string(clock_name_id);
    gc_mark_string(init_name_id);

    // Active VM value stack.
    var si: i64 = 0;
    while si < vm_stack_top {
        gc_mark_value(vm_stack[si]);
        si += 1;
    }

    // Active call frames' closures.
    var fj: i32 = 0;
    while fj < vm_frame_count {
        gc_mark_closure(call_frames[fj].closure);
        fj += 1;
    }

    // Open upvalue list.
    var u = vm_open_upvalues;
    while u != -1 {
        if u < 0 || u >= upvalues.items.len { break; }
        let next = upvalues.items[u].next;
        gc_mark_upvalue(u);
        u = next;
    }

    gc_drain_mark_work();
    let live_bytes = gc_sweep();

    gc_debt = 0;
    let doubled = live_bytes * 2;
    gc_threshold = if doubled > GC_MIN_THRESHOLD { doubled } else { GC_MIN_THRESHOLD };
    gc_collections += 1;
    gc_closure_work.clear();
    gc_upvalue_work.clear();
    gc_class_work.clear();
    gc_instance_work.clear();
    gc_bound_work.clear();
}

fn gc_maybe_collect(needed: i64) {
    if gc_debt + needed >= gc_threshold {
        gc_collect();
    }
    gc_debt += needed;
}

fn gc_reset() {
    gc_debt = 0;
    gc_threshold = GC_MIN_THRESHOLD;
    gc_collections = 0;
    gc_closure_work.clear();
    gc_upvalue_work.clear();
    gc_class_work.clear();
    gc_instance_work.clear();
    gc_bound_work.clear();
}

// --- runtime GC-managed allocations --------------------------------------

// Allocate a closure slot and its zero-initialized run of upvalue ids.
// The caller has synced vm_stack_top and roots the new closure immediately.
fn new_closure(fid: i32) -> i32 {
    let n = funs[fid].upvalue_count;
    gc_maybe_collect(64 + (n as i64) * 56);
    var start: i32 = 0;
    if n > 0 {
        let run = closure_upvalues.alloc_slice(n);
        start = closure_upvalues.items.range_index(run) as i32;
    }
    let id = closures.alloc_index(Closure {
        fun: fid,
        upvalue_start: start,
        upvalue_count: n,
        alive: true,
        marked: false,
    }) as i32;
    return id;
}

// Concatenate two interned strings, returning the interned id of the result.
// The caller has synced vm_stack_top and keeps both operand strings on the
// value stack so a collection triggered here marks them as roots.
fn concat_strings(a: i32, b: i32) -> i32 {
    let la = strs.items[a].len;
    let lb = strs.items[b].len;
    let total = la + lb;
    gc_maybe_collect(total + 64);

    let sa = string_bytes(a);
    let sb = string_bytes(b);
    var off: i64 = 0;
    if total > 0 {
        let run = str_bytes.alloc_slice(total);
        for i in la { run[i] = sa[i]; }
        for j in lb { run[la + j] = sb[j]; }
        off = str_bytes.items.range_index(run);
    }
    let sl = str_bytes.items[off..off + total];
    let h = hash(sl);
    let found = intern_find(sl, h);
    if found >= 0 {
        if total > 0 { str_bytes.free_slice(sl); }
        return found;
    }
    return intern_string(off, total, h);
}

fn new_class(name_id: i32) -> i32 {
    gc_maybe_collect(64);
    let id = classes.alloc_index(ClassObj {
        name: name_id,
        methods: -1,
        alive: true,
        marked: false,
    }) as i32;
    return id;
}

fn new_instance(klass_id: i32) -> i32 {
    gc_maybe_collect(64);
    let id = instances.alloc_index(InstanceObj {
        klass: klass_id,
        fields: -1,
        alive: true,
        marked: false,
    }) as i32;
    return id;
}

fn new_bound_method(receiver: Value, method_cid: i32) -> i32 {
    gc_maybe_collect(48);
    let id = bound_methods.alloc_index(BoundMethod {
        receiver: receiver,
        method: method_cid,
        alive: true,
        marked: false,
    }) as i32;
    return id;
}
