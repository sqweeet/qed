//! What C code may write or call, by every way that memory and functions can
//! reach it. `src/sema/border.rs` answers this for all analyses.
use super::cstruct::check_by_value;
use super::narrow::check_c;
use super::prover_audit::{refuses, verify};
use super::*;

const ENUM: &str = "enum C { R, G, B }\nfn mark(c: C) -> int {\n    match c { C.R => { return 10; } C.G => { return 20; } C.B => { return 30; } }\n}\n";
const POINT: &str = "struct P { x: int; }\n";
const HEADERS: &str = "#include <stdarg.h>\n#include <stdbool.h>\n#include <stdint.h>\ntypedef int64_t W;\n";

/// Strict mode refuses the program, and in all other modes a check stops it
/// before it prints anything.
fn stops(name: &str, code: &str, by_value: bool, source: &str, c: &str) {
    refuses(name, code, source);
    let dir = TestDir(temp_test_dir(&format!("border_{}", name.replace(' ', "_"))));
    fs::write(dir.0.join("main.qed"), source).unwrap();
    fs::write(dir.0.join("native.c"), format!("{HEADERS}{c}")).unwrap();
    for (mode, mut opts) in super::backend_audit::modes() {
        if by_value && !mode.starts_with('c') {
            continue;
        }
        opts.extra_c_files = vec![dir.0.join("native.c")];
        let (exit, out, err) = compile_and_watch(&dir.0, "main.qed", opts);
        assert!(exit != 0 && out.is_empty(), "{name}, {mode}: {out}");
        assert!(err.starts_with("RUNTIME CONTRACT VIOLATION") || err.starts_with("panic"), "{name}, {mode}: {err}");
    }
}

#[test]
fn an_enum_that_c_can_write_is_checked() {
    let cases: &[(&str, bool, &str, &str)] = &[
        ("function behind dots", false,
            "extern fn vc(n: i32, ...) -> int;\nfn cb(c: C) -> int { println(mark(c)); return 1; }\nfn main() { vc(1, cb); }",
            "W vc(int n, ...) { va_list l; va_start(l, n); W (*f)(int) = va_arg(l, void *); va_end(l); return f(7); }"),
        ("object behind dots", false,
            "struct S { c: C; }\nextern fn vc(n: i32, ...) -> int;\nfn main() { let s = new S { c: C.R }; vc(1, s); println(mark(s.c)); }",
            "W vc(int n, ...) { va_list l; va_start(l, n); W *p = va_arg(l, void *); va_end(l); *p = 7; return 1; }"),
        ("array behind dots", false,
            "extern fn vc(n: i32, ...) -> int;\nfn main() { let s = [C.R, C.G]; vc(1, s.ptr); println(mark(s[1])); }",
            "W vc(int n, ...) { va_list l; va_start(l, n); W *p = va_arg(l, void *); va_end(l); p[1] = 7; return 1; }"),
        ("pointer in a C struct", true,
            "struct T { c: C; }\nextern struct S { t: *T; }\nextern fn vc(s: S);\nfn main() { let t = new T { c: C.R }; vc(S { t: t }); println(mark(t.c)); }",
            "typedef struct { W *t; } S; void vc(S s) { *s.t = 7; }"),
        ("object as ptr", false,
            "struct T { c: C; }\nextern fn vc(p: ptr);\nfn main() { let t = new T { c: C.R }; vc(t as ptr); println(mark(t.c)); }",
            "void vc(W *p) { *p = 7; }"),
        ("object in an object as ptr", false,
            "struct T { c: C; }\nstruct D { t: *T; }\nextern fn vc(p: ptr);\nfn main() { let t = new T { c: C.R }; vc(new D { t: t } as ptr); println(mark(t.c)); }",
            "void vc(W **p) { **p = 7; }"),
        ("result of a C function", false,
            "struct T { c: C; }\nextern fn vc() -> *T;\nfn main() { let t = vc(); println(mark(t.c)); }",
            "static W cell = 7; W *vc(void) { return &cell; }"),
        ("cast result of a C function", false,
            "struct T { c: C; }\nextern fn vc() -> ptr;\nfn main() { let t = vc() as *T; println(mark(t.c)); }",
            "static W cell = 7; W *vc(void) { return &cell; }"),
        ("result of a C function called through a field", false,
            "struct F { f: fn() -> C; }\nextern fn vc() -> C;\nfn main() { let f = new F { f: vc }; println(mark(f.f())); }",
            "int vc(void) { return 7; }"),
    ];
    for (name, by_value, source, c) in cases {
        stops(name, "E0319", *by_value, &format!("{ENUM}{source}"), c);
    }
}

#[test]
fn a_c_function_called_through_a_value_may_write() {
    let write = "void pp(W *p) { *p = 7; }";
    let behind = "W vp(int n, ...) { va_list l; va_start(l, n); W *p = va_arg(l, void *); va_end(l); *p = 7; return 0; }";
    let cases: &[(&str, bool, &str, &str)] = &[
        ("variable", false,
            "extern fn pp(p: *P);\nfn main() { let p = new P { x: 1 }; let f = pp; f(p); println([10, 20][p.x]); }", write),
        ("parameter", false,
            "extern fn pp(p: *P);\nfn go(f: fn(*P) -> void, p: *P) requires p.x == 1 { f(p); println([10, 20][p.x]); }\nfn main() { go(pp, new P { x: 1 }); }", write),
        ("field", false,
            "struct F { f: fn(*P) -> void; }\nextern fn pp(p: *P);\nfn main() { let p = new P { x: 1 }; let f = new F { f: pp }; f.f(p); println([10, 20][p.x]); }", write),
        ("variable with a C struct", true,
            "extern struct S { p: *P; }\nextern fn pp(s: S);\nfn main() { let p = new P { x: 1 }; let f = pp; f(S { p: p }); println([10, 20][p.x]); }",
            "typedef struct { W *p; } S; void pp(S s) { *s.p = 7; }"),
        ("dots", false,
            "extern fn vp(n: i32, ...) -> int;\nfn main() { let p = new P { x: 1 }; vp(1, p); println([10, 20][p.x]); }", behind),
        ("dots in a function", false,
            "extern fn vp(n: i32, ...) -> int;\nfn get(p: *P) -> int requires p.x == 1 { vp(1, p); return [10, 20][p.x]; }\nfn main() { println(get(new P { x: 1 })); }", behind),
        ("callback behind dots", false,
            "let g = 1;\nextern fn vc(n: i32, ...) -> int;\nfn cb() -> int { g = 7; return 1; }\nfn main() { g = 1; vc(1, cb); println([10, 20][g]); }",
            "W vc(int n, ...) { va_list l; va_start(l, n); void *p = va_arg(l, void *); va_end(l); return ((W (*)(void))p)(); }"),
        ("object in an object as ptr", false,
            "struct D { p: *P; }\nextern fn vc(p: ptr);\nfn main() { let p = new P { x: 1 }; vc(new D { p: p } as ptr); println([10, 20][p.x]); }",
            "void vc(W **p) { **p = 7; }"),
        ("object in an object by a value", false,
            "struct D { p: *P; }\nextern fn vc(p: ptr);\nfn main() { let p = new P { x: 1 }; let f = vc; f(new D { p: p } as ptr); println([10, 20][p.x]); }",
            "void vc(W **p) { **p = 7; }"),
        ("pointer out of an object as ptr", false,
            "struct D { p: *P; }\nextern fn vc(p: ptr) -> *int;\nfn main() { let p = new P { x: 1 }; let q = vc(new D { p: p } as ptr); p.x = 1; q[0] = 7; println([10, 20][p.x]); }",
            "W *vc(W **p) { return *p; }"),
        ("callback in an object as ptr", false,
            "let g = 1;\nstruct F { f: fn() -> int; }\nextern fn vc(p: ptr) -> int;\nfn cb() -> int { g = 7; return 1; }\nfn main() { g = 1; vc(new F { f: cb } as ptr); println([10, 20][g]); }",
            "W vc(void **p) { return ((W (*)(void))*p)(); }"),
    ];
    for (name, by_value, source, c) in cases {
        stops(name, "E0405", *by_value, &format!("{POINT}{source}"), c);
    }
}

/// C leaves the upper bits of narrow arguments undefined, also when a struct by
/// value stands in front of them.
#[test]
fn a_callback_behind_dots_takes_structs_and_narrow_numbers() {
    check_by_value("border_dots_struct", "enum K { N = -1, Z = 0, P = 1 }
extern struct S2 { a: int; b: int; }
extern fn vc(n: i32, ...) -> int;
fn many(a: S2, b: S2, c: S2, d: S2, u: u8, t: bool, k: K, i: i32) -> int { println(a.a, d.b, u, t, k == K.N, i); return 1; }
fn few(a: S2, k: K) -> int { println(a.b, k); return 2; }
fn index(a: S2, u: u8) -> int { let t = new int[256]; t[5] = 50; println(t[u as int]); return 3; }
fn main() { println(vc(0, many)); println(vc(1, few)); println(vc(2, index)); }", &format!("{HEADERS}
typedef struct {{ W a, b; }} S2;
W vc(int n, ...) {{
    va_list l; va_start(l, n); void *f = va_arg(l, void *); va_end(l);
    S2 s = {{1, 2}};
    if (n == 0) return ((W (*)(S2, S2, S2, S2, uint8_t, bool, int, int))f)(s, s, s, s, 5, 1, -1, -7);
    if (n == 1) return ((W (*)(S2, int))f)(s, -1);
    return ((W (*)(S2, W))f)(s, 0x77777705);
}}
"), "1 2 5 true true -7\n1\n2 N\n2\n50\n3\n");
}

#[test]
fn c_does_not_get_narrow_functions_in_memory() {
    let enums = "enum K { N = -1, Z = 0 }\nstruct S { f: fn(K) -> int; }\nfn cb(k: K) -> int { return 1; }\n";
    let numbers = "struct S { f: fn(u8, i32) -> int; }\nfn cb(a: u8, b: i32) -> int { return 1; }\n";
    for head in [enums, numbers] {
        for (name, rest) in [
            ("typed", "extern fn vc(p: *S) -> int;\nfn main() { vc(new S { f: cb }); }"),
            ("ptr", "extern fn vc(p: ptr) -> int;\nfn main() { vc(new S { f: cb } as ptr); }"),
            ("dots", "extern fn vc(n: i32, ...) -> int;\nfn main() { vc(1, new S { f: cb }); }"),
            ("value", "extern fn vc(p: *S) -> int;\nfn main() { let g = vc; g(new S { f: cb }); }"),
            ("array", "extern fn vc(p: ptr) -> int;\nfn main() { let a = [cb]; vc(a.ptr as ptr); }"),
            ("nested", "struct D { s: *S; }\nextern fn vc(p: ptr) -> int;\nfn main() { vc(new D { s: new S { f: cb } } as ptr); }"),
            ("result", "extern fn vc() -> *S;\nfn main() { let s = vc(); s.f = cb; }"),
        ] {
            let error = verify(&format!("{head}{rest}"), VerifyMode::Hybrid).expect_err(name);
            assert_eq!(error.code, "E0301", "{name}: {error}");
            assert!(error.message.contains("cannot call it correctly"), "{name}: {error}");
        }
    }
}

/// A parameter list shows what C can pass, `...` does not.
#[test]
fn a_function_behind_dots_takes_what_a_callback_can() {
    for param in ["int[]", "fn(int) -> int", "P", "Option<int>"] {
        refuses(param, "E0301", &format!("import std.option {{ Option }};\n{POINT}extern fn vc(n: i32, ...) -> int;
fn cb(x: {param}) -> int {{ return 1; }}\nfn main() {{ vc(1, cb); }}"));
    }
}

/// Functions of `int` and `ptr` work in memory, and a narrow result is cleared.
/// Narrow functions stay usable where C does not get them.
#[test]
fn c_calls_and_makes_functions_in_memory() {
    check_c("border_table", "import std.vec;
struct Table { add: fn(int) -> int; low: fn(int) -> i32; bit: fn(int) -> bool; }
struct Own { f: fn(u8) -> u8; }
extern fn fill(t: *Table) -> int;
extern fn each(f: fn(i32, u8) -> int) -> int;
fn add(x: int) -> int { return x + 1; }
fn low(x: int) -> i32 { return 1; }
fn bit(x: int) -> bool { return false; }
fn pair(a: i32, b: u8) -> int { return a as int * 10 + b as int; }
fn next(b: u8) -> u8 { return b + 1; }
fn main() {
    let t = new Table { add: add, low: low, bit: bit };
    println(fill(t), t.low(3), t.bit(1), t.bit(2));
    println(each(pair));
    let v = new_vec<fn(u8) -> u8>();
    v.push(next);
    let owner = new Own { f: v[0] };
    println(owner.f(4));
}
", &format!("{HEADERS}
typedef struct {{ W (*add)(W); W (*low)(W); W (*bit)(W); }} T;
static W low(W x) {{ return (W)0x7700000000 - x + (x << 1); }}
static W bit(W x) {{ return 0x5500 | (x & 1); }}
W fill(T *t) {{ t->low = low; t->bit = bit; return t->add(41); }}
W each(W (*f)(W, W)) {{ return f((W)0x7700000000 | 0xfffffffb, 0x7702); }}
"), "42 3 true false\n-48\n5\n");
}

/// `f` may be the C function or the one of the program: both have to be right.
#[test]
fn the_memory_check_sees_a_c_function_behind_a_value() {
    let head = "struct B { n: int; }
struct H { b: *B; }
extern fn peek(h: *H) -> int;
fn quiet(h: *H) -> int { return 1; }
fn pick(c: bool) -> fn(*H) -> int { if c { return peek; } return quiet; }
fn main() { let b = new B { n: 1 }; let h = new H { b: b }; free(b);";
    refuses("direct", "E0406", &format!("{head} println(peek(h)); }}"));
    refuses("value", "E0406", &format!("{head} let f = pick(true); println(f(h)); }}"));
    verify(&format!("{head} println(quiet(h)); }}"), VerifyMode::Strict).unwrap();
}

#[test]
fn the_thread_check_sees_a_c_function_behind_a_value() {
    let head = "import std.thread { parallel_for };
struct B { n: int; }
extern fn poke(b: *B);
fn quiet(b: *B) { }
fn pick(c: bool) -> fn(*B) -> void { if c { return poke; } return quiet; }
fn main() { parallel_for(4, new B { n: 1 }, f); }\n";
    refuses("direct", "E0422", &format!("{head}fn f(b: *B, i: int) {{ poke(b); }}"));
    refuses("value", "E0422", &format!("{head}fn f(b: *B, i: int) {{ let g = pick(true); g(b); }}"));
    verify(&format!("{head}fn f(b: *B, i: int) {{ quiet(b); }}"), VerifyMode::Strict).unwrap();
}

/// The type of a `Mutex` does not say what it leads to: its one field is a `ptr`.
#[test]
fn c_reaches_what_a_mutex_holds() {
    let program = |call: &str| format!("import std.thread;\n{ENUM}struct F {{ c: C; }}\nextern fn vc(n: i32, ...);
fn main() {{ let m = thread.new_mutex(new F {{ c: C.R }}); {call} let g = m.lock(); let s = g.value; println(mark(s.c)); }}");
    refuses("mutex", "E0319", &program("vc(1, m);"));
    refuses("object with a mutex", "E0319", &program("").replace("fn main", "struct App { m: *thread.Mutex<*F>; }\nextern fn start(a: ptr);\nfn main")
        .replace("let g", "start(new App { m: m } as ptr); let g"));
    verify(&program("vc(1, 2);"), VerifyMode::Strict).unwrap();
}

/// The place where C or a cast puts the number lies behind another pointer. It
/// must not get into the last arm, whose payload is read, nor index a table.
#[test]
fn an_enum_behind_a_cast_or_dots_is_checked_wherever_it_goes() {
    let uses = [
        ("nested", "E0319", "fn go(z: Z) -> str { let r: Result<Z, str> = Ok(z); return match r { Ok(Z.P) => \"p\", Ok(Z.Q) => \"q\", Err(e) => e }; }"),
        ("flat", "E0319", "fn go(z: Z) -> str { return match z { Z.P => \"p\", Z.Q => \"q\" }; }"),
        ("table", "E0405", "fn look(z: Z, a: int[]) -> int requires a.len == 2 { return a[z as int]; }\nfn go(z: Z) -> int { return look(z, [1, 2]); }"),
    ];
    let dots = "W vf(int n, ...) { va_list l; va_start(l, n); W *p = va_arg(l, W *); va_end(l); *p = 77; return 0; }";
    let ways = [
        ("dots", "extern fn vf(n: i32, ...) -> int;\nfn main() { let z = [Z.P]; vf(1, z.ptr); println(go(z[0])); }", dots),
        ("field", "struct I { p: *int; }\nstruct H { p: *Z; }\nfn main() { let n = new int[1]; n[0] = 77; let i = new I { p: n }; let h = i as ptr as *H; println(go(h.p[0])); }", ""),
        ("slice", "struct I { p: int[]; }\nstruct H { p: Z[]; }\nfn main() { let i = new I { p: [77] }; let h = i as ptr as *H; println(go(h.p[0])); }", ""),
        ("pointer", "fn main() { let n = new int[1]; n[0] = 77; let c = new *int[1]; c[0] = n; let h = c as ptr as **Z; println(go(h[0][0])); }", ""),
        ("vec", "import std.vec;\nfn main() { let v: *Vec<int> = new_vec(); v.push(77); let h = v as ptr as *Vec<Z>; for z in h { println(go(z)); } }", ""),
        ("result", "struct K { f: fn() -> int; }\nstruct L { f: fn() -> Z; }\nfn n() -> int { return 77; }\nfn main() { let k = new K { f: n }; let l = k as ptr as *L; println(go(l.f())); }", ""),
    ];
    for (way, main, c) in ways {
        for (name, code, go) in uses {
            let (import, main) = main.split_once(";\n").filter(|_| main.starts_with("import")).map_or((String::new(), main), |(i, rest)| (format!("{i};\n"), rest));
            stops(&format!("{way} {name}"), code, false, &format!("{import}enum Z {{ P, Q }}\n{go}\n{main}"), c);
        }
    }
    // The parameter is an enum on one side only.
    refuses("parameter", "E0301", "enum Z { P, Q }\nfn go(z: Z) -> int { return [1, 2][z as int]; }
struct K { f: fn(Z) -> int; }\nstruct L { f: fn(int) -> int; }
fn main() { let k = new K { f: go }; let l = k as ptr as *L; println(l.f(77)); }");
}

/// Their bits are no number, so no call may clear a part of them.
#[test]
fn an_enum_with_payloads_is_not_narrow() {
    check_c("border_payload", "struct F { find: fn(int) -> Option<int>; is: fn(int) -> bool; put: fn(Option<int>) -> int; }
extern fn keep(p: ptr);
fn find(n: int) -> Option<int> { if n > 1 { return Some(n * 1000000007); } return None; }
fn is(n: int) -> bool { return n > 1; }
fn put(n: Option<int>) -> int { return n.unwrap_or(-5); }
fn main() {
    let f = new F { find: find, is: is, put: put };
    keep(f as ptr);
    println(f.find(7).unwrap_or(0), f.find(1).unwrap_or(-3), f.is(2), f.put(f.find(9)));
}", &format!("{HEADERS}void keep(void *p) {{ (void)p; }}\n"), "7000000049 -3 true 9000000063\n");
}

/// C gives any names it likes to its functions. Only `free` of `std` is known.
#[test]
fn a_c_function_is_not_trusted_by_its_name() {
    refuses("free", "E0319", &format!("{ENUM}struct T {{ c: C; }}
extern fn free(p: ptr);
fn main() {{ let t = new T {{ c: C.R }}; free(t as ptr); println(mark(t.c)); }}"));
    refuses("malloc", "E0319", &format!("{ENUM}struct T {{ c: C; }}
extern fn malloc(n: int) -> ptr;
fn main() {{ let t = malloc(8) as *T; println(mark(t.c)); }}"));
}

/// A field that C may have changed is read once, on either side of `||`.
#[test]
fn a_bounds_check_after_a_c_call_is_understood() {
    verify("import std.vec;
extern fn touch(v: *Vec<int>);
fn at(v: *Vec<int>, i: int) -> int {
    touch(v);
    if i < 0 || i >= v.len { return 0; }
    let first = v.get(i);
    touch(v);
    if i >= 0 && i < v.len { first += v.get(i); }
    return first;
}
fn main() { println(at(new_vec(), 3)); }", VerifyMode::Strict).unwrap();
    refuses("written between", "E0402", "import std.vec;
extern fn touch(v: *Vec<int>) -> bool;
fn at(v: *Vec<int>, i: int) -> int {
    touch(v);
    if i < 0 || i >= v.len || touch(v) { return 0; }
    return v.get(i);
}
fn main() { println(at(new_vec(), 3)); }");
    refuses("other branch", "E0402", "import std.vec;
extern fn touch(v: *Vec<int>);
fn at(v: *Vec<int>, i: int) -> int {
    touch(v);
    if i == 5 || i >= v.len { return v.get(i); }
    return 0;
}
fn main() { println(at(new_vec(), 3)); }");
}
