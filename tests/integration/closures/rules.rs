//! Which closures are refused, and what the prover knows after a call.

use super::super::memory_audit::{rejected, runs};
use super::super::prover_audit::{proves, traps, verify};
use super::super::{backend_audit, VerifyMode};

#[test]
fn a_closure_must_not_outlive_what_it_borrows() {
    for (code, text, source) in [
        ("E0406", "a value borrowed from local 's'", r##"fn bad() -> closure() -> int { let s = f"a{1}"; return fn() -> int => s.len; }
fn main() -> int { println(bad()()); return 0; }"##),
        ("E0406", "a variable that this closure uses", r##"fn main() -> int { let v: *Vec<closure() -> int> = new_vec(); for i in 0..2 { let s = f"a{i}"; v.push(fn() -> int => s.len); } println(v[0]()); return 0; }"##),
        ("E0406", "went out of scope", r##"fn main() -> int { let fs = make (closure() -> int)[2]; if fs.len > 0 { let s = f"a{1}"; fs[0] = fn() -> int => s.len; } println(fs[0]()); return 0; }"##),
        ("E0406", "may replace this element", r##"fn main() -> int { let s = f"a{1}"; let fs = make (closure() -> int)[2]; fs[0] = move fn() -> int => s.len; let g = fs[0]; fs[0] = fn() -> int => 1; println(g()); return 0; }"##),
        ("E0406", "use of moved value 's'", r##"fn main() -> int { let s = f"a{1}"; let f = move fn() -> int => s.len; println(s); println(f()); return 0; }"##),
        ("E0406", "borrowed from local 's'", r##"struct B { cb: closure() -> int; }
fn mk() -> B { let s = f"a{1}"; let b = B { cb: fn() -> int => s.len }; return b; }
fn main() -> int { println(mk().cb()); return 0; }"##),
        ("E0406", "use of moved value 'f'", r##"fn call(own f: closure() -> int) -> int { return f(); }
fn main() -> int { let s = f"a{1}"; let f = move fn() -> int => s.len; println(call(f)); println(f()); return 0; }"##),
        ("E0406", "its owner 'v' was moved", r##"fn main() -> int { let v = new_vec<int>(); v.push(1); let f = fn() -> int => v[0]; let w = move v; free(w); println(f()); return 0; }"##),
        ("E0406", "'n' was freed", r##"struct N { x: int; }
fn main() -> int { let n = new N { x: 1 }; let f = fn() -> int => n.x; free(n); println(f()); return 0; }"##),
        ("E0406", "'t' points to freed memory", r##"fn main() -> int { let s = f"a{1}"; let f = fn() { s = f"b{2}"; }; let t = s; f(); println(t); return 0; }"##),
        ("E0406", "'x' points to freed memory", r##"fn main() -> int { let v = new_vec<str>(); v.push(f"a{1}"); let x = v[0]; let f = fn() { v.clear(); }; f(); println(x); return 0; }"##),
        ("E0406", "'g' points to freed memory", r##"fn main() -> int { let v: *Vec<closure() -> int> = new_vec(); let s = f"a{1}"; v.push(move fn() -> int => s.len); let g = v[0]; v.clear(); println(g()); return 0; }"##),
        ("E0406", "may release 'v'", r##"fn main() -> int { let v = [1,2].map(fn(x: int) -> str => f"{x}"); v.each(fn(a: str) { v.clear(); println(a); }); println(v); return 0; }"##),
        ("E0406", "may release 'v'", r##"fn main() -> int { let v = [5,4,3,2,1,9,8].map(fn(x: int) -> str => f"long string number {x}"); v.sort_by(fn(a: str, b: str) -> int { v.clear(); println(a, b); return a.len - b.len; }); println(v); return 0; }"##),
        ("E0406", "may release 'v'", r##"fn main() -> int { let v = [5,4,3,2,1,9,8].map(fn(x: int) -> str => f"long string number {x}"); v.sort_by(fn(a: str, b: str) -> int { v.push("zzz"); println(a, b); return a.len - b.len; }); println(v); return 0; }"##),
        ("E0406", "may release 'v'", r##"fn k(p: *str, f: closure(str) -> void) { f(p[0]); }
fn h(v: *Vec<str>, f: closure(str) -> void) { k(v.data, f); }
fn main() -> int { let v = [5,4].map(fn(x: int) -> str => f"long string number {x}"); h(v, fn(s: str) { v.clear(); println(s); }); return 0; }"##),
        ("E0406", "'m' is released", r##"// replace a closure while it runs
struct M { own step: closure() -> void; n: int; own name: str; }
fn main() -> int { let m = new M { step: fn() { }, n: 0, name: f"m{1}" }; let s = f"big string {5}";
 m.step = move fn() { println(s); m.step = fn() { println("second"); }; println(s); }; m.step(); m.step(); return 0; }"##),
        ("E0406", "'v' is released", r##"fn main() -> int { let v: *Vec<closure() -> void> = new_vec(); let s = f"abc{1}"; v.push(move fn() { v.clear(); println(s); }); v[0](); return 0; }"##),
        ("E0410", "while iterating", r##"fn main() -> int { let v: *Vec<closure() -> void> = new_vec(); let s = f"abc{1}"; v.push(move fn() { println(s); }); v.push(fn() { v.clear(); println("c"); }); for f in v { f(); } println(v.len); return 0; }"##),
        ("E0406", "the value belongs to 'n'", r##"struct N { v: int; }
fn main() -> int { let n = new N { v: 1 }; let g = fn() { free(n); }; g(); println(n.v); return 0; }"##),
        ("E0406", "which takes ownership", r##"struct N { v: int; }
fn eat(own n: *N) -> int { return n.v; }
fn main() -> int { let n = new N { v: 1 }; let g = move fn() -> int => eat(n); println(g()); println(g()); return 0; }"##),
        ("E0406", "borrowed from local 's'", r##"fn get() -> str { let s = f"a{1}"; let f = fn() -> str => s; return f(); }
fn main() -> int { println(get()); return 0; }"##),
        ("E0406", "its owner 'v' went out of scope", r##"fn main() -> int { let g: closure() -> int = fn() -> int => 1; if true { let v = [1,2,3]; g = fn() -> int => v.len; } println(g()); return 0; }"##),
        ("E0406", "does not live long enough", r##"fn keep(v: *Vec<closure() -> int>, own f: closure() -> int) { v.push(f); }
fn bad(v: *Vec<closure() -> int>) { let s = f"a{1}"; keep(v, fn() -> int => s.len); }
fn main() -> int { let v: *Vec<closure() -> int> = new_vec(); bad(v); println(v[0]()); return 0; }"##),
        ("E0406", "its owner 's' went out of scope", r##"fn hold(v: *Vec<closure() -> int>, s: str) { v.push(fn() -> int => s.len); }
fn main() -> int { let v: *Vec<closure() -> int> = new_vec(); { let s = f"a{1}"; hold(v, s); } println(v[0]()); return 0; }"##),
    ] {
        rejected("closure_borrow", source, code, &[text]);
    }
}

#[test]
fn closures_are_refused_where_they_do_not_fit() {
    for (code, text, source) in [
        ("E0301", "expects 'fn(int) -> int', found 'closure(int) -> int'", r##"fn ap(f: fn(int) -> int) -> int { return f(1); }
fn main() -> int { let k = 1; println(ap(fn(x: int) -> int => x + k)); return 0; }"##),
        ("E0301", "argument 4 of 'qsort' expects 'fn(ptr, ptr) -> int'", r##"extern fn qsort(p: ptr, n: int, s: int, f: fn(ptr, ptr) -> int) -> void;
fn main() -> int { let k = 1; let a = [1,2]; qsort(a.ptr as ptr, 2, 8, fn(x: ptr, y: ptr) -> int => k); return 0; }"##),
        ("E0301", "expected 'fn(int) -> int'", r##"fn main() -> int { let k = 1; let f = fn(x: int) -> int => x + k; let g: fn(int) -> int = f; println(g(1)); return 0; }"##),
        ("E0309", "the loop variable 'i'", r##"fn main() -> int { for (let i = 0; i < 3; i += 1) { let f = fn() { i += 1; }; f(); } return 0; }"##),
        ("E0301", "cannot be compared", r##"fn main() -> int { let k = 1; let f = fn() -> int => k; if f == f { println(1); } return 0; }"##),
        ("E0301", "cannot be a key", r##"fn main() -> int { let m: *Map<closure() -> int, int> = new_map(); return 0; }"##),
        ("E0317", "a closure has one owner", r##"fn main() -> int { let v: *Vec<closure() -> int> = new_vec(); let s = f"a{1}"; v.push(move fn() -> int => s.len); let w = v.clone(); println(w[0]()); return 0; }"##),
        ("E0301", "this branch gives", r##"fn main() -> int { let k = 1; let c = if k > 0 { fn() -> int => 1 } else { fn() -> int => k }; return 0; }"##),
        ("E0402", "has requires/ensures contracts", r##"fn g(x: int) -> int requires x > 0 { return x; }
fn main() -> int { let c: closure(int) -> int = g; return c(0); }"##),
        ("E0317", "needs a number for each element", r##"fn main() -> int { let v = ["a"]; v.sort_by_key(fn(s: str) -> str => s); return 0; }"##),
        ("E0301", "expects 'closure(int) -> str'", r##"fn main() -> int { let v = [1]; println(v.map(fn(s: str) -> str => s)); return 0; }"##),
    ] {
        let error = verify(source, VerifyMode::Hybrid).expect_err(text);
        assert_eq!(error.code, code, "{error}");
        assert!(error.to_string().contains(text), "{error}");
    }
}

#[test]
fn functions_without_captures_stay_c_callbacks() {
    backend_audit::check_all("closure_callback", r##"
extern fn qsort(p: ptr, n: int, s: int, f: fn(ptr, ptr) -> i32) -> void;
fn down(a: ptr, b: ptr) -> int { return (b as *int)[0] - (a as *int)[0]; }
fn main() {
    let a = [3, 1, 2];
    qsort(a.ptr as ptr, 3, 8, fn(x: ptr, y: ptr) -> int => (x as *int)[0] - (y as *int)[0]);
    println(a);
    qsort(a.ptr as ptr, 3, 8, down);
    println(a);
}
"##, "[1, 2, 3]\n[3, 2, 1]\n");
}

#[test]
fn the_prover_forgets_only_what_a_closure_may_write() {
    proves("closure_pure", r##"
fn call(f: closure(int) -> int) -> int { return f(1); }
fn main() {
    let a = [1, 2, 3];
    let i = 1;
    let n = 5;
    let pure = fn(x: int) -> int => x + n;
    pure(3);
    call(pure);
    prove(n == 5);
    println(a[i]);
    let w = 1;
    let put = fn() { w = 2; };
    put();
    prove(i == 1);
    println(w, a[i]);
}
"##, "2\n2 2\n");
    for source in [
        "fn main() { let w = 1; let put = fn() { w = 9; }; put(); prove(w == 1); }",
        "fn main() { let a = [1, 2]; let w = 1; let put = fn() { w = 9; }; put(); println(a[w]); }",
        "fn main() { let w = 1; let put = fn() { w = 9; }; let all = fn() { put(); }; all(); prove(w == 1); }",
        "struct S { x: int; } fn call(f: closure() -> void) { f(); }
         fn main() { let s = new S { x: 1 }; call(fn() { s.x = 5; }); prove(s.x == 1); free(s); }",
        "fn call(f: closure() -> void) { f(); }
         fn main() { let xs = [1, 2]; let f = fn() { xs[0] = 8; }; xs[0] = 2; call(f); prove(xs[0] == 2); }",
    ] {
        assert!(verify(source, VerifyMode::Strict).is_err(), "{source}");
        traps("closure_writes", source, "");
    }
    // The result of a closure is unknown, and never a false counterexample.
    let known = "fn main() { let k = 3; let f = fn(x: int) -> int => x + k; let r = f(1); prove(r == 4); println(r); }";
    assert_eq!(verify(known, VerifyMode::Hybrid).unwrap().disproven_count(), 0);
    runs("closure_result", known, "4\n");
}
