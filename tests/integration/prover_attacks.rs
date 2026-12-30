//! Attacks on the strict prover from the independent review of 0.3. Each program
//! has a proof that is false when it runs, and mixes features that were built
//! apart: closures, interfaces, threads, C pointers and narrow numbers.
use super::prover_audit::refuses;
use super::*;

const SETUP: &str = r#"
import std.vec { Vec, new_vec }; import std.map { Map, new_map }; import std.option { Option };
import std.thread { spawn, start, new_mutex, new_channel, new_atomic, parallel_for, Channel, AtomicInt };
struct B { n: int; }
struct PZ { x: int; y: int; }
struct W8 { a: i8; b: u8; w: u16; i: i32; u: u32; }
extern struct Ext { x: i32; y: i16; n: int; }
interface I { fn go(self) -> int; fn val(self) -> int ensures result >= 0; }
extern fn keep_ext(p: *Ext) -> void;
extern fn poke_ext() -> void;
extern fn eachp(p: *int, f: fn(*int) -> void) -> void;
"#;

/// Every program is `(name, code of the error, source)`.
fn all_refused(cases: &[(&str, &str, &str)]) {
    for (name, code, source) in cases {
        refuses(name, code, &format!("{SETUP}{source}"));
    }
}

/// A closure changes a variable or a field that the proof still knows.
#[test]
fn false_proofs_about_closures_are_refused() {
    all_refused(&[
        ("nested_closure", "E0400", r#"
fn main() { let n = 1; let f = fn() { let g = fn() { n = 2; }; g(); }; f(); prove(n == 1); }
"#),
        ("closure_in_vec", "E0400", r#"
fn main() { let n = 1; let v = new_vec<closure() -> void>(); v.push(fn() { n = 2; }); for f in v { f(); } prove(n == 1); }
"#),
        ("call_between_operands", "E0400", r#"
fn main() { let n = 3; let f = fn() -> int { n = 0 - 3; return 1; }; let s = n + f() + n; prove(s == 7); }
"#),
        ("closure_cuts_the_slice", "E0405", r#"
fn main() { let a = make int[4]; let cut = fn() { a = make int[1]; }; for i in 0..a.len { if i == 1 { cut(); } a[i] = 1; } }
"#),
        ("closure_moves_the_counter", "E0405", r#"
fn main() { let i = 0; let a = make int[5]; let bump = fn() { i = 0 - 9; }; let k = 0; while i < 5 && k < 9 { k += 1; if k == 3 { bump(); } println(a[i]); i += 1; } }
"#),
        ("closure_changes_alias", "E0400", r#"
fn two(a: *B, f: closure() -> void) { a.n = 1; f(); prove(a.n == 1); }
fn main() { let b = new B { n: 0 }; two(b, fn() { b.n = 3; }); }
"#),
    ]);
}

/// The method behind an interface value is known only at run time.
#[test]
fn false_proofs_about_interfaces_are_refused() {
    all_refused(&[
        ("interface_through_pointer", "E0400", r#"
struct C { r: *B; }
impl I for C { fn go(self) -> int { self.r.n = 0 - 5; return 1; } fn val(self) -> int { return 1; } }
fn main() { let b = new B { n: 2 }; let s: I = new C { r: b }; s.go(); prove(b.n >= 0); }
"#),
        ("interface_runs_closure", "E0400", r#"
struct C { own f: closure() -> void; }
impl I for C { fn go(self) -> int { let f = self.f; f(); return 1; } fn val(self) -> int { return 1; } }
fn main() { let n = 2; let s: I = new C { f: fn() { n = 0 - 2; } }; s.go(); prove(n == 2); }
"#),
        ("interface_narrow_state", "E0400", r#"
struct C { own m: *Map<int, int>; k: u8; }
impl I for C { fn go(self) -> int { self.k += 100; self.m[self.k as int] = 1; return self.m.len; } fn val(self) -> int { return self.k as int; } }
fn main() { let c = new C { m: new_map<int, int>(), k: 200 }; let s: I = c; let a = s.val(); s.go(); let b = s.val(); prove(b >= a); }
"#),
        ("interface_atomic", "E0400", r#"
struct C { own c: *AtomicInt; }
impl I for C { fn go(self) -> int { return self.c.add(1); } fn val(self) -> int { let z = self.c.load(); if z < 0 { return 0; } return z; } }
fn main() { let s: I = new C { c: new_atomic(1) }; let a = s.val(); s.go(); let b = s.val(); prove(a == b); }
"#),
    ]);
}

/// Another thread or a lock changes the value.
#[test]
fn false_proofs_about_threads_are_refused() {
    all_refused(&[
        ("mutex_value", "E0400", r#"
fn main() { let m = new_mutex(1); let a = m.lock(); let k = a.value; a.unlock(); let t = m.clone(); let th = start(move fn() { let g = t.lock(); g.value = 9; g.unlock(); }); th.join(); let b = m.lock(); prove(b.value == k); }
"#),
        ("thread_result", "E0400", r#"
fn main() { let r = spawn(fn() -> int => 0 - 3).join(); prove(r >= 0); }
"#),
        ("parallel_index", "E0400", r#"
fn main() { parallel_for(4, 0, fn(s: int, i: int) { prove(i < 3); }); }
"#),
    ]);
}

/// Memory changes through C code, a cast pointer or a second name.
#[test]
fn false_proofs_about_memory_are_refused() {
    all_refused(&[
        ("c_keeps_the_pointer", "E0400", r#"
fn main() { let e = new Ext { x: 1, y: 2, n: 3 }; keep_ext(e); e.n = 3; poke_ext(); prove(e.n == 3); }
"#),
        ("c_callback", "E0400", r#"
fn cb(p: *int) { p[0] = 0 - 1; }
fn main() { let p = new int[1]; p[0] = 5; eachp(p, cb); prove(p[0] == 5); }
"#),
        ("cast_pointer", "E0400", r#"
extern
struct R { a: i32; b: i32; }
fn main() { let q = new R { a: 1, b: 1 }; let r = q as *int; r[0] = 0 - 1; prove(q.b == 1); }
"#),
        ("module_vec_cleared", "E0402", r#"
let g: *Vec<int> = new_vec<int>();
fn main() { g.push(1); let v = g; if v.len > 0 { g.clear(); println(v[0]); } }
"#),
        ("map_changed_by_closure", "E0400", r#"
fn main() { let m = new_map<int, int>(); m[1] = 5; let n = m.len; let f = fn() { m.remove(1); }; f(); prove(m.len == n); }
"#),
    ]);
}

/// Narrow numbers wrap around.
#[test]
fn false_proofs_about_numbers_are_refused() {
    all_refused(&[
        ("narrow_field", "E0400", r#"
fn f(w: *W8) { prove(w.a >= 0); }
fn g(w: *W8) { for i in 0..200 { w.a += 1; } }
fn main() { let w = new W8 { a: 0, b: 0, w: 0, i: 0, u: 0 }; for i in 0..200 { if w.a >= 100 { w.a += 100; } else { w.a = 100; } if i == 1 { f(w); } } }
"#),
        ("narrow_global", "E0400", r#"
let g: u16 = 65535;
fn inc() { g += 1; }
fn main() { let k = g as int; inc(); prove(g as int > k); }
"#),
        ("narrow_index", "E0405", r#"
fn f(a: i32[], i: u32) { let k = (i * 4) as int; if i as int < a.len { println(a[k / 4 + 1]); } }
fn main() { f([1], 0); }
"#),
        ("narrow_sum", "E0400", r#"
fn main() { let a: u8[] = [250, 10]; let s: u8 = 0; for x in a { s += x; } prove(s as int == 260); }
"#),
    ]);
}

/// The same shapes with a true claim: strict mode proves them, and the checks
/// that `--keep-checks` leaves in the program never fail.
#[test]
fn true_claims_of_the_same_shape_are_proven_and_hold() {
    let source = format!("{SETUP}{}", r#"
struct C { r: *B; }
impl I for C {
    fn go(self) -> int { self.r.n = 5; return 1; }
    fn val(self) -> int { if self.r.n < 0 { return 0; } return self.r.n; }
}
fn widen(x: i8) { let y = (x as int) + 1; prove(y > x as int); }
fn after_call(s: I, b: *B) { s.go(); b.n = 2; prove(b.n == 2); }
fn main() {
    let n = 1;
    let m = 2;
    let f = fn() { m = 5; };
    f();
    prove(n == 1);
    let b = new B { n: 3 };
    let s: I = new C { r: b };
    s.go();
    prove(s.val() >= 0);
    after_call(s, b);
    widen(127);
    widen(-128);
    let v = new_vec<int>();
    v.push(4);
    v.push(6);
    let sum = 0;
    for i in 0..v.len { sum += v[i]; }
    let bytes: u8[] = [250, 10];
    let small: u8 = 0;
    for x in bytes { small += x; }
    prove(small as int <= 255);
    println(m, b.n, sum, small);
}
"#);
    let dir = TestDir(temp_test_dir("prover_attacks"));
    fs::write(dir.0.join("main.qed"), source).unwrap();
    for codegen in [qed::backend::Codegen::C, qed::backend::Codegen::Asm] {
        let opts = BuildOptions { verify_mode: Some(VerifyMode::Strict), keep_checks: true, codegen, ..Default::default() };
        assert_eq!(compile_and_run(&dir.0, "main.qed", opts), (0, "5 2 10 4\n".to_string()));
    }
}
