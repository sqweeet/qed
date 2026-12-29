//! A field that no statement of the program can make negative counts as
//! `>= 0`. Anything that could write another value turns this off.
use super::prover_audit::{proves, refuses, traps};

#[test]
fn the_length_of_a_collection_is_never_negative() {
    proves("natural_vec", r#"
import std.vec;
import std.option;
import std.map;
import std.set;
fn first(v: *Vec<int>) -> Option<int> { if v.len == 0 { return None; } return Some(v[0]); }
fn lens(v: *Vec<int>, m: *Map<int, int>, s: *Set<int>) {
    prove(v.len >= 0);
    prove(v.cap >= 0);
    prove(m.len >= 0);
    prove(s.len >= 0);
}
fn main() {
    let v = new_vec<int>();
    println(first(v).is_some());
    v.push(4);
    v.push(5);
    v.insert(0, 3);
    v.truncate(2);
    println(first(v).unwrap_or(0), v.len);
    let m = new_map<int, int>();
    m[4] = 5;
    let s = new_set<int>();
    s.insert(3);
    s.remove(3);
    lens(v, m, s);
}
"#, "false\n3 2\n");
}

#[test]
fn a_counter_in_a_struct_is_never_negative() {
    proves("natural_counter", r#"
struct Ring { head: int; used: int; data: int[]; }
impl Ring {
    fn take(self: *Ring) -> int {
        if self.used == 0 { return 0; }
        self.used -= 1;
        return self.used;
    }
    fn put(self: *Ring) { if self.used < self.data.len { self.used += 1; } }
}
fn room(r: *Ring) -> int[] { return make int[r.used]; }
fn main() {
    let r = new Ring { head: 0, used: 0, data: make int[4] };
    r.put();
    r.put();
    println(r.take(), room(r).len);
}
"#, "1 1\n");
}

/// `need` is only safe if `n` is never negative, and the program breaks that.
fn broken(name: &str, rest: &str) {
    let source = format!("struct Box {{ n: int; m: int; }}\nfn need(b: *Box) -> int {{ let a = make int[b.n]; return a.len; }}\n{rest}");
    refuses(name, "E0405", &source);
}

#[test]
fn any_other_write_turns_it_off() {
    broken("a store", "fn main() { let b = new Box { n: 0, m: 0 }; b.n = -1; println(need(b)); }");
    broken("a first value", "fn main() { let b = new Box { n: -1, m: 0 }; println(need(b)); }");
    broken("a store of a parameter", "fn set(b: *Box, k: int) { b.n = k; }\nfn main() { let b = new Box { n: 0, m: 0 }; set(b, -3); println(need(b)); }");
    broken("an overflow", "fn add(b: *Box) { b.n += 1; }\nfn main() { let b = new Box { n: 0, m: 0 }; add(b); println(need(b)); }");
    broken("a step below zero", "fn sub(b: *Box) { b.n -= 1; }\nfn main() { let b = new Box { n: 0, m: 0 }; sub(b); println(need(b)); }");
    broken("a chain of fields", "fn swap(b: *Box) { b.n = b.m; }\nfn main() { let b = new Box { n: 0, m: 0 }; b.m = -1; swap(b); println(need(b)); }");
    broken("a pointer cast", "fn main() { let b = new Box { n: 0, m: 0 }; let p = b as *int; p[0] = -1; println(need(b)); }");
    broken("C code", "extern fn fill(b: *Box);\nfn main() { let b = new Box { n: 0, m: 0 }; fill(b); println(need(b)); }");
    broken("C code behind a raw pointer", "extern fn fill(b: ptr);\nfn main() { let b = new Box { n: 0, m: 0 }; fill(b as ptr); println(need(b)); }");
    broken("a copy", "struct Wrap { inner: Box; }\nfn need_in(w: *Wrap) -> int { let a = make int[w.inner.n]; return a.len; }\nfn main() { let w = new Wrap { inner: Box { n: 0, m: 0 } }; let c = Box { n: 0 - 2, m: 1 }; w.inner = c; println(need_in(w)); }");
    broken("a variable of the module", "let low = -1;\nfn main() { let b = new Box { n: low, m: 0 }; println(need(b)); }");
    // All fields of the struct are dropped here, and nothing may stay behind.
    broken("every field", "fn set(b: *Box, k: int) { b.n = k; b.m = k; }\nfn main() { let b = new Box { n: 0, m: 0 }; println(need(b)); }");
}

#[test]
fn a_length_that_the_program_overwrites_keeps_its_checks() {
    traps("natural_spoiled", r#"
import std.vec;
fn first(v: *Vec<int>) -> int { if v.len == 0 { return 0; } return v[0]; }
fn spoil(v: *Vec<int>, n: int) { v.len = n; }
fn main() {
    let v = new_vec<int>();
    println(first(v));
    spoil(v, -1);
    println(first(v));
    v.len = 0;
}
"#, "0\n");
}
