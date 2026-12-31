//! An enum value is one of its variants, unless something can store another
//! number. Also: a check that is removed after its proof teaches nothing.
use super::narrow::check_c;
use super::prover_audit::{proves, refuses, traps, verify};
use super::VerifyMode;

/// `n` has a match without `_`, so its proof needs a real variant.
const HEAD: &str = r#"
import std.vec;
import std.map;
enum E { A = 5, B = 9 }
fn n(e: E) -> int { match e { E.A => { return 5; } E.B => { return 9; } } }
"#;

#[test]
fn an_enum_value_is_one_of_its_variants() {
    let good = r#"
struct T { e: E; }
fn f(e: E) -> int ensures result == 5 || result == 9 { return e as int; }
fn g(t: *T, a: E[], v: *Vec<E>) -> int ensures result != 7 && result >= 5 && result <= 9 {
    if a.len > 0 { let r = a[0] as int; prove(r == 5 || r == 9); }
    if v.len > 0 { let r = v[0] as int; prove(r == 5 || r == 9); }
    let s = 0;
    for x in v { s = x as int; prove(s != 6); }
    return t.e as int;
}
fn main() {
    let v = new_vec<E>();
    v.push(E.A);
    println(f(E.B));
    println(g(new T { e: E.A }, [E.B], v));
}
"#;
    proves("enum_variants", &format!("{HEAD}{good}"), "9\n5\n");
    let tables = r#"
enum C { R, G, B }
fn name(c: C, t: int[]) -> int requires t.len == 3 { return t[c as int]; }
fn main() { println(name(C.B, [1, 2, 3])); }
"#;
    proves("enum_table", tables, "3\n");
}

#[test]
fn elements_of_containers_are_variants() {
    let source = r#"
struct T { e: E; k: int; }
fn next(i: int) -> E { println(i); return E.B; }
fn main() {
    let v = new_vec<T>();
    v.push(T { e: E.A, k: 1 });
    v[0].k += n(v[0].e);
    v[0].e = next(3);
    println(n(v[0].e) + v[0].k);
    for i, x in v { println(i + n(x.e)); }
    let m = new_map<str, E>();
    m.insert("a", E.B);
    println(n(m["a"]));
    for k, e in m { println(n(e)); }
}
"#;
    proves("enum_containers", &format!("{HEAD}{source}"), "3\n15\n9\n9\n9\n");
}

/// Each program gets a number that is no variant into an `E`.
#[test]
fn other_numbers_in_an_enum_are_not_assumed_away() {
    let programs = [
        ("zeroed", r#"
fn main() { let a = make E[2]; let k = a[0] as int; prove(k == 5 || k == 9); println(k); }
"#),
        ("zeroed_field", r#"
struct T { e: E; k: int; }
fn main() { let a = make T[2]; println(n(a[1].e)); }
"#),
        ("cast_in_requires", r#"
fn f(k: int) requires (k as E) as int == k { prove(k == 5 || k == 9); println(k); }
fn main() { f(3); }
"#),
        ("cast_in_invariant", r#"
fn id(e: E) -> E { return e; }
fn main() { let k = 3; let i = 0; while i < 2 invariant (id(k as E) as int) == (id(k as E) as int) { i += 1; } prove(k == 5 || k == 9); println(k); }
"#),
        ("moved_element", r#"
struct S { e: E; own name: str; }
fn main() { let a = make S[1]; a[0] = S { e: E.B, name: "x" + "y" }; let t = move a[0]; println(t.name); println(a[0].e as int); println(n(a[0].e)); }
"#),
        ("moved_field", r#"
struct S { e: E; own name: str; }
struct H { s: S; }
fn main() { let h = new H { s: S { e: E.B, name: "x" + "y" } }; let t = move h.s; println(t.name); println(h.s.e as int); println(n(h.s.e)); }
"#),
        ("moved_literal", r#"
struct S { e: E; own name: str; }
fn main() { let a = [S { e: E.B, name: "x" + "y" }]; let t = move a[0]; println(t.name); println(a[0].e as int); println(n(a[0].e)); }
"#),
        ("unfilled", r#"
fn main() { let v = new_vec<E>(); v.push(E.A); let e = v.data[2]; println(e as int); println(n(e)); }
"#),
        ("unfilled_alias", r#"
fn main() { let v = new_vec<E>(); v.push(E.A); let d = v.data; let e = d[2]; println(e as int); println(n(e)); }
"#),
        ("own_check", r#"
fn my__check_index(v: *Vec<E>, i: int) -> int { return i; }
fn main() { let v = new_vec<E>(); v.push(E.A); println(n(v.data[my__check_index(v, 2)])); }
"#),
    ];
    for (name, source) in programs {
        refuses(name, "E0319", &format!("{HEAD}{source}"));
    }
}

#[test]
fn zeroed_enums_stop_the_program() {
    let source = r#"fn main() { let a = make E[2]; println(1); let k = a[0] as int; prove(k == 5 || k == 9); println(k); }"#;
    traps("enum_zeroed", &format!("{HEAD}{source}"), "1\n");
    let source = r#"
fn f(k: int) requires k == 3 || (k as E) as int == k { println(k); prove(k == 5 || k == 9); println("no"); }
fn main() { f(3); }
"#;
    // The contract holds for 3 and says nothing about the variants.
    let guarded = format!("{HEAD}{source}");
    assert_eq!(verify(&guarded, VerifyMode::Hybrid).expect_err(&guarded).code, "E0400");
    // Without the guard the cast fails for certain. One with an unknown number does not
    // stop the program, and still teaches nothing.
    let bare = guarded.replace("k == 3 || ", "");
    let unknown = format!("import std.os;\n{}", bare.replace("f(3)", "f(os.args().len + 3)"));
    traps("enum_contract", &unknown, "3\n");
    assert_eq!(verify(&bare, VerifyMode::Hybrid).expect_err(&bare).code, "E0314");
}

#[test]
fn c_calls_a_function_with_any_number() {
    let source = r#"
enum E { A = 5, B = 9 }
fn f(e: E) -> int { let k = e as int; if k == 5 || k == 9 { return 1; } return 0; }
extern fn call_me(f: fn(E) -> int) -> int;
fn main() { println(call_me(f)); }
"#;
    check_c("enum_from_c", source, "long long call_me(long long (*f)(long long)) { return f(3); }", "0\n");
}

/// The first check is proven, so it does not run and rules nothing out.
#[test]
fn removed_checks_teach_nothing() {
    let null = r#"
struct P { x: int; }
fn f(p: *P) { prove(p.x == p.x); println("f"); prove(p != null); println("no"); }
fn main() { f(null); }
"#;
    traps("removed_null", null, "f\n");
    let contracts = r#"
fn half(n: int, d: int) -> int
    requires d == 0 || n / d == n / d
    ensures d == 0 || result / d == result / d
{
    let i = 0;
    while i < 1 invariant d == 0 || n / d == n / d { i += 1; }
    println("h");
    prove(d != 0);
    return n;
}
fn main() { println(half(4, 0)); }
"#;
    // The contracts hold for zero and do not rule it out.
    assert_eq!(verify(contracts, VerifyMode::Hybrid).expect_err(contracts).code, "E0400");
    // Without the guards the first one divides by zero.
    let bare = contracts.replace("d == 0 || ", "");
    let unknown = format!("import std.os;\n{}", bare.replace("half(4, 0)", "half(4, os.args().len)"));
    traps("removed_contracts", &unknown, "");
    assert_eq!(verify(&bare, VerifyMode::Hybrid).expect_err(&bare).code, "E0404");
}
