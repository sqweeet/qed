//! Contracts that call functions with contracts of their own. The inner check
//! was made over the arguments of the outer call, and one more than three
//! levels down was left out.
use super::backend_audit::{check_all, modes};
use super::prover_audit::verify;
use super::*;

const GET: &str = "import std/os;
struct S { k: int; list: int[]; }
fn get(q: int, i: int) -> int requires i >= 0 && i < 3 { return q * 10 + i; }
fn sum(a: int, b: int, c: int) -> int requires get(a, 0) == a * 10 && get(b, c) == b * 10 + c { return a + b; }
fn none() -> int { return os.args().len; }
impl S {
    fn at(self, i: int) -> int requires i >= 0 && i < 2 { return self.k * 10 + i; }
    fn put(self: *S, i: int, by: int) requires self.at(by) >= 0 && self.at(i - 5) >= 0 { self.k += i; }
}
";

/// The program stops with `message`, and nothing that prints "no" runs.
fn stops(cases: &[(&str, &str, &str)]) {
    let dir = temp_test_dir("nested_contracts_stop");
    for (name, source, message) in cases {
        fs::write(dir.join("main.qed"), format!("{GET}{source}\n")).unwrap();
        for (mode, opts) in modes() {
            let exe = dir.join("program");
            qed::compile_to_binary(&dir.join("main.qed"), &exe, &opts).unwrap_or_else(|e| panic!("{name}, {mode}: {e}"));
            let done = std::process::Command::new(&exe).output().unwrap();
            let text = [done.stdout, done.stderr].concat();
            let text = String::from_utf8_lossy(&text);
            assert!(!done.status.success() && !text.contains("no"), "{name}, {mode}: {text}");
            assert!(text.contains(message), "{name}, {mode}: {text}");
        }
    }
    let _ = fs::remove_dir_all(&dir);
}

/// `get` returns both of its arguments, so each contract tells what it was given.
#[test]
fn an_inner_check_reads_its_own_arguments() {
    let source = format!("{GET}
fn less(q: int, i: int) requires get(q, i - 5) == 11 {{ println(q, i); }}
fn moved(q: int, i: int) requires get(i - 7, q - 7) == 10 {{ println(q, i); }}
fn both(x: int, y: int) -> int requires sum(y, x, 2) > 0 ensures get(result, 1) == x * 10 + 1 {{ return x; }}
fn count(n: int) -> int {{
    let i = 0;
    while i < n invariant get(i, i - i) == i * 10 {{ i += 1; }}
    return i;
}}
fn main() {{
    less(none() + 1, none() + 6);
    moved(none() + 7, none() + 8);
    println(both(none() + 40, none() + 50));
    println(count(none() + 1));
    let s = new S {{ k: 4, list: [1] }};
    s.put(none() + 6, none() + 1);
    let t = S {{ k: 5, list: [2] }};
    t.put(none() + 5, none());
    println(s.k, t.k);
}}\n");
    check_all(
        "nested_contracts",
        &source,
        "1 6\n7 8\n40\n1\n10 10\n",
    );
}

#[test]
fn a_broken_inner_contract_stops_the_program() {
    let get = "'i >= 0 && i < 3' of 'get'";
    stops(&[
        ("shifted", "fn f(q: int, i: int) requires get(q, i + 5) == q {} fn main() { f(none(), none()); println(\"no\"); }", get),
        ("swapped", "fn f(q: int, i: int) requires get(i, q) == i {} fn main() { f(none() + 3, none()); println(\"no\"); }", get),
        ("result", "fn f(q: int) -> int ensures get(1, result + 1) == 1 { return q; } fn main() { f(none() + 2); println(\"no\"); }", get),
        ("invariant", "fn main() { let i = none(); while i < 5 invariant get(7, i) == 70 + i { i += 1; } println(\"no\"); }", get),
        ("for", "fn main() { for i in none()..5 invariant get(7, i) == 70 + i { } println(\"no\"); }", get),
        ("method", "fn main() { let s = new S { k: 1, list: [1] }; s.put(none() + 1, none()); println(\"no\"); }", "'i >= 0 && i < 2' of 'S.at'"),
    ]);
}

#[test]
fn every_level_is_checked() {
    let chain = "fn d(i: int) -> bool requires i < 3 { assert(i < 3, \"no\"); return true; }
fn c(i: int) -> bool requires d(i + 1) { return true; }
fn b(i: int) -> bool requires c(i + 1) { return true; }
fn a(i: int) -> bool requires b(i + 1) { return true; }
fn z(i: int) -> bool requires a(i + 1) { return true; }
fn main() { println(\"no\", z(none())); }";
    let own = "fn f(n: int) -> bool requires n != 7 && (n == 0 || f(n - 1)) { assert(n != 7, \"no\"); return true; }
fn main() { println(f(none() + 6)); println(\"no\", f(none() + 20)); }";
    stops(&[("chain", chain, "'i < 3' of 'd'"), ("own", own, "of 'f'")]);
}

/// The checks go on until the contract ends.
#[test]
fn a_contract_may_call_its_own_function() {
    let source = "import std/os;
let limit: int = 3;
struct S { k: int; }
impl S {
    fn ok(self, n: int) -> bool requires n < 1 || self.ok(n - 1) { return self.k > 0; }
    fn deep(self: *S, n: int) -> bool requires n < 1 || self.deep(n - 1) { return self.k > 0; }
}
fn down(n: int) -> bool requires n == 0 || down(n - 1) { return n >= 0; }
fn even(n: int) -> bool requires n == 0 || odd(n - 1) { return true; }
fn odd(n: int) -> bool requires n == 0 || even(n - 1) { return true; }
fn above(n: int) -> bool requires n < limit || above(n - 1) { return n < 100; }
fn text(s: str, n: int) -> bool requires n == 0 || text(s + \"x\", n - 1) { return s.len < 50; }
fn main() {
    let n = os.args().len;
    let s = S { k: 1 };
    println(down(n + 500), even(n + 20), above(n + 20), text(\"a\", n + 12), s.ok(n + 9), s.deep(n + 9));
}\n";
    check_all("nested_contracts_self", source, "true true true true true true\n");
}

/// An invariant with a method call crashed the compiler.
#[test]
fn an_invariant_checks_its_inner_contracts() {
    let source = "import std/os;
struct S { k: int; }
impl S { fn at(self, i: int) -> int requires i >= 0 && i < 2 { return self.k * 10 + i; } }
fn get(q: int, i: int) -> int requires i >= 0 && i < 3 { return q; }
fn down(n: int) -> bool requires n < 1 || down(n - 1) { return true; }
fn main() {
    let i = os.args().len;
    let s = S { k: 2 }; let t = new S { k: 3 };
    while i < 3 invariant get(7, i % 3) == 7 && s.at(i % 2) >= 20 invariant t.at(i % 2) >= 30 && down(i) { i += 1; }
    for j in i..6 invariant j == 6 || get(j, j - 3) == j { print(j, \"\"); }
    println(i);
}\n";
    check_all("nested_invariants", source, "3 4 5 3\n");
}

/// What is only checked at run time is not proven.
#[test]
fn strict_mode_does_not_count_an_inner_contract_as_proven() {
    for source in [
        "fn f(n: int) -> bool requires n == 0 || f(n - 1) { return true; } fn main() { println(f(9)); }",
        "fn g(q: int, i: int) requires get(q, i + 5) == q {} fn main() { g(1, 1); }",
        "fn g(q: int) -> int ensures get(result, q) == q { return q; } fn main() { println(g(7)); }",
    ] {
        let error = verify(&format!("{GET}{source}\n"), VerifyMode::Strict).expect_err(source);
        assert!(["E0401", "E0402"].contains(&error.code), "{source}: {error}");
    }
}
