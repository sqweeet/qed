//! Programs from the prover audit. Each one was accepted, rejected or compiled
//! wrongly before its fix, so every test here pins a real defect.
use super::*;

/// The program must print the same output with and without the optimizer.
fn runs(name: &str, source: &str, expected: &str) {
    let dir = TestDir(temp_test_dir(name));
    fs::write(dir.0.join("main.qed"), source).unwrap();
    for enabled in [false, true] {
        let opts = BuildOptions { opt: OptConfig { enabled }, ..Default::default() };
        let (code, out) = compile_and_run(&dir.0, "main.qed", opts);
        assert_eq!((code, out.as_str()), (0, expected), "{name}, opt={enabled}");
    }
}

#[test]
fn tail_calls_see_every_read_of_a_rebound_parameter() {
    // The parameters were rebound in an order that overwrote a value still
    // needed by a string length, a format string or an indirect call.
    runs("tco_indirect", r#"
fn dbl(x: int) -> int { return x * 2; }
fn sum(n: int, acc: int, g: fn(int) -> int) -> int {
    if n == 0 { return acc; }
    return sum(n - 1, acc + g(n), g);
}
fn main() { println(sum(4, 0, dbl)); }
"#, "20\n");
    runs("tco_strlen", r#"
fn f(s: str, acc: int, k: int, t: str) -> int {
    if k == 0 { return acc; }
    return f(t, acc + s.len, k - 1, t);
}
fn main() { println(f("abcdefgh", 0, 2, "x")); }
"#, "9\n");
    runs("tco_strbuild", r#"
fn f(n: int, acc: int) -> int {
    if n == 0 { return acc; }
    return f(n / 10, acc + f"{n}".len);
}
fn w(n: int, acc: int) { if n == 0 { println(acc); return; } w(n - 1, acc + f"{n}{acc}".len); }
fn main() { println(f(1234, 0)); w(12, 0); }
"#, "10\n35\n");
    runs("tco_order", r#"
fn inc(x: int) -> int { println("i", x); return x + 1; }
fn a(n: int, m: int, g: fn(int) -> int) -> int { if n >= 5 { return m; } return a(m, g(n), g); }
fn main() { println(a(0, 1, inc)); }
"#, "i 0\ni 1\ni 1\ni 2\ni 2\ni 3\ni 3\ni 4\ni 4\n5\n");
}

#[test]
fn nested_self_calls_are_found_in_every_expression() {
    runs("tco_nested", r#"
fn a(n: int) -> int { if n < 2 { return n; } return f"{a(n - 2)}".len + a(n - 1); }
fn b(n: int, g: fn(int) -> int) -> int { if n < 2 { return n; } return g(b(n - 2, g)) + b(n - 1, g); }
fn dbl(x: int) -> int { return 2 * x + 1; }
fn main() { println(a(9), b(7, dbl)); }
"#, "9 85\n");
}
