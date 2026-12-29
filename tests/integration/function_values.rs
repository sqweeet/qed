//! `fn(...) -> ... { ... }` in the place of an expression.

use super::*;

const PRELUDE: &str = r#"
import std.sort { sort_by };
import std.vec { Vec, new_vec };
struct N { v: int; own s: str; }
struct Command { name: str; run: fn(int) -> int; }
fn node(v: int) -> *N { return new N { v: v, s: f"n{v}" }; }
fn each(v: *Vec<int>, f: fn(int) -> void) { for x in v { f(x); } }
fn apply<T, U>(x: T, f: fn(T) -> U) -> U { return f(x); }
fn best<T>(a: T[], better: fn(T, T) -> bool) -> T {
    let found = a[0];
    for x in a { if better(x, found) { found = x; } }
    return found;
}
fn least<T>(a: T[]) -> T { return best(a, fn(x: T, y: T) -> bool => x < y); }
fn run(x: int, f: fn(int) -> int = fn(x: int) -> int => x * 2) -> int { return f(x); }
"#;

#[test]
fn functions_are_written_where_they_are_used() {
    backend_audit::check_all("function_values", &(PRELUDE.to_string() + r#"
fn main() {
    let inc = fn(x: int) -> int { return x + 1; };
    println(inc(1));
    let a = [3, 1, 2];
    sort_by(a, fn(x: int, y: int) -> int => y - x);
    println(a);
    let nodes = [node(2), node(1)];
    sort_by(nodes, fn(a: *N, b: *N) -> int => a.v - b.v);
    for n in nodes { print(n.s, ""); free(n); }
    let v = new_vec<int>();
    v.push(1);
    v.push(2);
    each(v, fn(x: int) { print(x * 10, ""); });
    each(v, fn(x: int) => print(x, ""));
    println();
    println(apply(4, fn(x: int) -> float => x as float / 8.0), apply("ab", fn(s: str) -> int => s.len));
    println(least([3, 1, 2]), least([2.5, 0.5]), best(["aa", "b", "ccc"], fn(a: str, b: str) -> bool => a.len > b.len));
    println(run(4), run(4, fn(x: int) -> int => x + 1));
    let ops: (fn(int, int) -> int)[] = [fn(a: int, b: int) -> int => a + b, fn(a: int, b: int) -> int => a - b];
    println(ops[0](5, 3), ops[1](5, 3));
    let commands = [new Command { name: "neg", run: fn(x: int) -> int => -x }];
    for c in commands { println(c.name, c.run(4)); free(c); }
    let nested = fn(x: int) -> int { let double = fn(y: int) -> int => y * 2; return double(x) + 1; };
    if nested(5) == 11 { println("nested"); }
}
"#), "2\n[3, 2, 1]\nn1 n2 10 20 1 2 \n0.5 2\n1 0.5 ccc\n8 5\n8 2\nneg -4\nnested\n");
}

#[test]
fn errors_name_the_function_by_its_line() {
    for (body, code, text) in [
        ("let k = 3; let f = fn(x: int) -> int => x + k;", "E0309", "undefined variable or constant 'k'"),
        ("let f = fn(x: int) -> int { };", "E0305", "function 'fn at line 16' returns 'int'"),
        ("let f = fn(x: int) -> int => \"a\";", "E0301", "expected 'int', found 'str'"),
        ("fn inner(x: int) { }", "E0205", "has no name of its own"),
        ("println(f\"{fn() -> int => 1}\");", "E0229", "inside a format string"),
        ("let f = fn(own n: *N) { };", "E0301", "consuming `own` parameter"),
    ] {
        let dir = TestDir(temp_test_dir("function_value_errors"));
        fs::write(dir.0.join("main.qed"), format!("{PRELUDE}fn main() {{ {body} }}")).unwrap();
        let err = qed::verify_file(&dir.0.join("main.qed"), VerifyMode::Hybrid, true).expect_err(body);
        assert_eq!(err.code, code, "{body}: {err}");
        assert!(err.message.contains(text), "{body}: {err}");
    }
}
