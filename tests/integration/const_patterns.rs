//! `Some(K)` with a constant `K` compares, as `(K, _)` does. It named the
//! payload in 0.2.0. `tests/matches.py` uses constants in random patterns.
use super::*;
use super::backend_audit::{check_all, modes};
use super::prover_audit::{proves, runs};

/// The code, the whole text and the hint of the error.
fn refused(name: &str, source: &str, code: &str, parts: &[&str]) {
    for mode in [VerifyMode::Hybrid, VerifyMode::Strict] {
        let Err(error) = super::prover_audit::verify(source, mode) else { panic!("{name} was accepted") };
        let text = format!("{error} {}", error.hint.clone().unwrap_or_default());
        assert!(error.code == code && parts.iter().all(|part| text.contains(part)), "{name}: {text}");
    }
}

#[test]
fn every_form_of_match_compares_with_the_constant() {
    let source = r#"
const K = 5;
fn value(o: Option<int>) -> int { return match o { Some(K) => 1, None => 2, _ => 3 }; }
fn statement(o: Option<int>) {
    match o { Some(3) => { println("three"); } Some(K) => { println("K", K); } Some(n) => { println(n); } None => { } }
}
fn if_let(o: Option<int>) -> int { return if let Some(K) = o { 1 } else { 0 }; }
fn let_else(o: Option<int>) -> str { let Some(K) = o else { return "no"; }; return "yes"; }
fn main() {
    println(value(Some(5)), value(Some(4)), value(None));
    statement(Some(3)); statement(Some(4)); statement(Some(5));
    println(if_let(Some(5)), if_let(Some(4)), if_let(None));
    if let Some(K) = Some(4) { println("bad"); }
    println(let_else(Some(5)), let_else(Some(4)), let_else(None));
    let n = 5;
    while let Some(K) = Some(n) { n += 1; }
    println(n);
}
"#;
    let expected = "1 3 2\nthree\n4\nK 5\n1 0 0\nyes no no\n6\n";
    check_all("const_forms", source, expected);
    proves("const_forms_strict", source, expected);
}

#[test]
fn the_payload_can_be_any_type_with_constants() {
    check_all("const_kinds", r#"
enum C { R, G }
const A: C = C.G;
const S = "x";
const B = true;
const U: u8 = 200;
const N = -3;
fn color(c: C) -> int { return match Some(c) { Some(A) => 1, Some(C.R) => 2, None => 3 }; }
fn truth(b: bool) -> int { return match Some(b) { Some(B) => 1, Some(false) => 2, None => 3 }; }
fn text(s: str) -> int { return match Some(s) { Some(S) => 1, _ => 2 }; }
fn byte(u: u8) -> int { return match Some(u) { Some(U) => 1, _ => 2 }; }
fn main() {
    println(color(C.G), color(C.R), truth(true), truth(false), text("x" + ""), text("y"), byte(200), byte(199));
    println(match Some(-3) { Some(N) => 1, _ => 2 });
}
"#, "1 2 1 2 1 2 1 2\n1\n");
}

#[test]
fn constants_stand_anywhere_in_a_pattern() {
    let source = r#"
const K = 5;
const L = 7;
enum V { A(int), B(int), N }
enum T { W((int, str)), S(str), Z(int) }
fn both(v: V) -> int { return match v { V.A(K) | V.B(L) => 1, V.N => 2, _ => 3 }; }
fn result(r: Result<int, int>) -> int { return match r { Ok(K) => 1, Err(K) => 2, Ok(n) => n, Err(e) => e }; }
fn take(own t: T) -> str { return match move t { T.Z(K) => "k", T.S(s) => s, T.W((K, s)) => s, _ => "rest" }; }
fn main() {
    println(both(V.A(5)), both(V.A(7)), both(V.B(7)), both(V.B(5)), both(V.N));
    println(result(Ok(5)), result(Err(5)), result(Ok(8)), result(Err(9)));
    println(take(T.Z(5)), take(T.Z(4)), take(T.S("s" + "")), take(T.W((5, "w" + ""))), take(T.W((4, "w" + ""))));
    println(match Some(Some(4)) { Some(Some(K)) => 1, _ => 2 }, match Some((5, "a")) { Some((K, s)) => s, _ => "no" });
    println(match (Some(5), 1) { (Some(K), n) => n, _ => 9 }, match Some((Some(4), 1)) { Some((Some(K), n)) => n, _ => 9 });
}
"#;
    check_all("const_anywhere", source, "1 3 1 3 2\n1 2 8 9\nk rest s w rest\n2 a\n1 9\n");
}

#[test]
fn imported_constants_compare_and_foreign_ones_do_not() {
    let module = "const K = 5;\nconst S = \"s\";\nfn is<T>(o: Option<T>, k: Option<int>) -> int { return match k { Some(K) => 100, Some(MINE) => MINE, _ => 0 }; }\n";
    let main = r#"
import "m.qed";
import n { K };
const MINE = 1;
fn main() {
    println(match Some(4) { Some(m.K) => 1, _ => 2 }, match Some(5) { Some(m.K) => 1, _ => 2 });
    println(match Some("t") { Some(m.S) => 1, _ => 2 }, match (Some("s"), 0) { (Some(m.S), _) => 1, _ => 2 });
    println(match Some(5) { Some(K) => 1, _ => 2 }, match Some(6) { Some(K) => 1, _ => 2 });
    println(match Some(5) { Some(S) => S, None => 0 });
    println(m.is(Some("a"), Some(5)), m.is(Some(1), Some(6)), m.is(Some(1), Some(1)));
}
"#;
    let dir = TestDir(temp_test_dir("const_imported"));
    fs::write(dir.0.join("m.qed"), module).unwrap();
    fs::write(dir.0.join("n.qed"), "const K = 6;\n").unwrap();
    fs::write(dir.0.join("main.qed"), main).unwrap();
    for (mode, opts) in modes() {
        let (code, out) = compile_and_run(&dir.0, "main.qed", opts);
        assert_eq!((code, out.as_str()), (0, "2 1\n2 1\n2 1\n5\n100 6 1\n"), "{mode}");
    }
}

#[test]
fn closures_see_the_constant() {
    check_all("const_closures", r#"
const K = 5;
fn main() {
    let sum = 0;
    match Some(5) { Some(K) => { let g = fn() { sum += K; }; g(); g(); } _ => { } }
    let is = fn(o: Option<int>) -> bool { return match o { Some(K) => true, _ => false }; };
    println(sum, is(Some(5)), is(Some(6)));
}
"#, "10 true false\n");
}

#[test]
fn a_constant_does_not_take_every_payload() {
    let in_match = |arms: &str| format!("const K = 5;\nfn main() {{ println(match Some(4) {{ {arms} }}); }}\n");
    refused("const_not_all", &in_match("Some(K) => 1, None => 2"), "E0319", &["nothing takes 'Some(_)'"]);
    refused("const_twice", &in_match("Some(K) => 1, Some(5) => 2, _ => 3"), "E0319", &["unreachable"]);
    runs("const_then_value", &in_match("Some(K) => 1, Some(4) => 2, _ => 3"), "2\n");
}

#[test]
fn a_constant_of_another_type_is_an_error() {
    let hint = "'K' is a constant";
    let source = |head: &str, value: &str| format!("{head}\nfn main() {{ println(match Some({value}) {{ Some(K) => 1, _ => 2 }}); }}\n");
    refused("const_str", &source("const K = \"a\";", "4"), "E0301", &["expects 'int', found 'str'", hint]);
    refused("const_float", &source("const K = 5;", "1.5"), "E0319", &["'float' has no pattern", hint]);
    refused("const_struct", &source("const K = 5; struct P { x: int; }", "P { x: 1 }"), "E0319", &["'P' has no pattern", hint]);
    refused("const_tuple", &source("const K = 5;", "(4, 1)"), "E0319", &["'(int, int)' has no pattern", hint]);
    refused("const_enum", &source("const K = 5; enum C { R, G }", "C.R"), "E0301", &["expects 'C', found 'int'", hint]);
}

/// It could mean both, and a closure would see only one of them.
#[test]
fn a_variable_that_hides_the_constant_is_an_error() {
    for (name, pattern, value) in [("hidden_payload", "Some(K)", "Some(4)"), ("hidden_part", "(K, _)", "(4, 1)")] {
        let source = format!("const K = 5;\nfn main() {{ let K = 4; println(match {value} {{ {pattern} => 1, _ => 2 }}); }}\n");
        refused(name, &source, "E0319", &["'K' is a constant and also a variable here", "rename the variable"]);
    }
}

#[test]
fn a_u64_constant_above_int_is_a_pattern() {
    check_all("const_u64", "const BIG: u64 = 18446744073709551615;
const MID: u64 = 9223372036854775808;
fn of(x: u64) -> int { match x { BIG => { return 1; } MID => { return 2; } _ => { return 3; } } }
fn inside(x: Option<u64>) -> int { match x { Some(BIG) => { return 1; } Some(v) => { return 2; } None => { return 0; } } }
fn main() { println(of(BIG), of(MID), of(7), inside(Some(BIG)), inside(Some(MID)), inside(None)); }", "1 2 3 1 2 0\n");
}
