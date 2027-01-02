//! What a contract does itself: `64 / x == 64 / x` always holds, but not where
//! `x` is zero. Such a contract was proven, and its check left out.
use super::backend_audit::{check_all, modes};
use super::prover_audit::{refuses, verify};
use super::*;

const START: &str = "import std/os;
enum C { R, G, B }
struct P { x: int; }
fn zero() -> int { return os.args().len; }
fn pos(x: int) -> int requires x > 0 { return x; }
";

/// Neither proven by strict mode nor skipped by the program, which stops with
/// `message`.
fn stops(cases: &[(&str, &str, &str, &str)]) {
    let dir = temp_test_dir("contract_operations");
    for (name, code, source, message) in cases {
        let source = format!("{START}{source}\n");
        refuses(name, code, &source);
        fs::write(dir.join("main.qed"), source).unwrap();
        for (mode, opts) in modes() {
            let (status, out, err) = compile_and_watch(&dir, "main.qed", opts);
            assert!(status != 0 && err.contains(message), "{name}, {mode}: {err}");
            assert!(!out.contains("went on"), "{name}, {mode}: {out}");
        }
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn a_contract_proves_its_divisions() {
    let message = "division by zero";
    stops(&[
        ("ensures", "E0404", "fn f(x: int) -> int ensures 64 / x == 64 / x { return x; } fn main() { println(f(0), \"went on\"); }", message),
        ("requires", "E0404", "fn f(x: int) requires 64 % x == 64 % x { println(\"went on\"); } fn main() { f(zero()); }", message),
        ("invariant", "E0404", "fn main() { let n = zero(); let i = 0; while i < 2 invariant 5 / n == 5 / n { i += 1; } println(\"went on\"); }", message),
        ("later", "E0404", "fn main() { let n = 3; let i = 0; while i < 3 invariant 5 / n == 5 / n { i += 1; n -= 1; } println(\"went on\"); }", message),
        ("wrong order", "E0404", "fn f(x: int) requires 64 / x == 64 / x || x == 0 { println(\"went on\"); } fn main() { f(zero()); }", message),
        ("struct by value", "E0404", "fn f(v: P) requires 8 / v.x == 8 / v.x { println(\"went on\"); } fn main() { f(P { x: zero() }); }", message),
        ("method", "E0404", "impl P { fn go(self: *P, k: int) requires self.x / k == self.x / k { println(\"went on\"); } }
fn main() { let p = new P { x: 4 }; p.go(zero()); }", message),
        ("three levels", "E0404", "fn d(n: int) -> int requires 10 / n == 10 / n { return n; }
fn e(n: int) -> int requires d(n) == 1 || true { return n; }
fn f(n: int) requires e(n) == 1 || true { println(\"went on\"); }
fn main() { f(zero()); }", message),
    ]);
}

#[test]
fn a_contract_proves_its_indexes_lengths_and_calls() {
    let bounds = "array index out of bounds";
    stops(&[
        ("index", "E0405", "fn f(a: int[], i: int) requires a[i] == a[i] || true { println(\"went on\"); } fn main() { f([1], zero() + 5); }", bounds),
        ("result", "E0405", "fn f(a: int[], i: int) -> int ensures a[result] >= 0 || true { return i; } fn main() { println(f([1], zero() - 1), \"went on\"); }", bounds),
        ("length", "E0405", "fn f(n: int) requires (make int[n]).len == n { println(\"went on\"); } fn main() { f(zero() - 1); }", "length"),
        ("call", "E0402", "fn f(n: int) requires pos(n) == 1 || true { println(\"went on\"); } fn main() { f(zero()); }", "precondition 'x > 0' of 'pos'"),
    ]);
}

/// What fails for certain is an error without `--strict` too.
#[test]
fn what_always_fails_is_an_error() {
    for (code, source) in [
        ("E0404", "fn f(x: int) requires 64 / x == 64 / x { } fn main() { f(0); }"),
        ("E0409", "fn f(p: *P) requires p.x == p.x { } fn main() { f(null); }"),
        ("E0402", "fn f(n: int) requires pos(n) == 1 || true { } fn main() { f(0); }"),
        ("E0402", "fn f(n: int) -> int ensures pos(n) == 1 || true { return n; } fn main() { println(f(zero())); }"),
        // Whoever gets to the division has a zero.
        ("E0404", "fn f(x: int) requires x == 0 && 64 / x == 64 / x || true { } fn main() { f(zero()); }"),
    ] {
        let error = verify(&format!("{START}{source}\n"), VerifyMode::Hybrid).expect_err(source);
        assert_eq!(error.code, code, "{source}: {error}");
    }
    let cast = "fn f(n: int) requires (n as C) == (n as C) { } fn main() { f(zero() + 9); }";
    refuses("cast", "E0314", &format!("{START}{cast}\n"));
}

/// An allocation that is skipped says nothing about its length.
#[test]
fn a_skipped_allocation_is_no_fact() {
    let source = "fn f(x: int) requires x > 4000000000000000000 || (make int[x]).len == x { prove(x < 4000000000000000001); } fn main() { f(1); }";
    refuses("skipped allocation", "E0400", &format!("{START}{source}\n"));
}

#[test]
fn what_a_contract_guards_is_proven() {
    let source = format!("{START}
fn near(x: int) -> int requires x == 0 || 64 / x == 64 / x ensures x != 0 && 64 % x == 64 % x || x == 0 {{ return x; }}
fn after(x: int) -> int requires x > 0 requires 64 / x == 64 / x ensures pos(x) == 1 || true {{ return x; }}
fn at(a: int[], i: int) -> int requires i < 0 || i >= a.len || a[i] == a[i] || true {{ return i; }}
fn field(p: *P) -> int requires p == null || p.x == p.x {{ return 1; }}
fn parts(a: int[], k: int) -> int requires k > 0 ensures a.len / k == a.len / k {{
    let s = 0; let i = 0;
    while i < a.len invariant i >= 0 && i <= a.len invariant 100 / k >= 0 invariant i == a.len || a[i] == a[i] || true {{ s += a[i]; i += 1; }}
    return s;
}}
fn main() {{ println(near(0), after(2), at([1], 7), field(null), field(new P {{ x: 1 }}), parts([1, 2], 2)); }}\n");
    let report = verify(&source, VerifyMode::Strict).unwrap();
    assert_eq!(report.runtime_count(), 0);
    check_all("guarded_contracts", &source, "0 2 7 1 1 3\n");
}
