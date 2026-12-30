//! Contracts that call functions with contracts of their own. The inner check
//! was made over the wrong arguments, and one four levels down was left out.
use super::backend_audit::{check_all, modes};
use super::*;

const GET: &str = "import std/os;
extern struct Q { k: int; n: int[3]; }
fn get(q: int, i: int) -> int requires i >= 0 && i < 3 { println(\"get\", i); return q; }
fn sum(a: int, b: int, c: int) -> int requires get(a, 0) == a && get(b, c) == b { return a + b; }
fn none() -> int { return os.args().len; }
";

#[test]
fn an_inner_check_reads_its_own_arguments() {
    let source = format!("{GET}
fn first(q: *Q, r: *Q) requires q != null && r != null && r.n[0] == 1 {{ q.n[0] = 2; }}
fn moved(q: int, i: int) requires get(i - 7, q - 7) == 1 {{ println(q, i); }}
fn both(x: int, y: int) -> int requires sum(y, x, 2) > 0 ensures get(result, 1) == x {{ return x; }}
fn main() {{
    let q = new Q {{ k: 1, n: [1, 2, 3] }};
    first(q, q);
    println(q.n[0]);
    moved(none() + 7, none() + 8);
    println(both(none() + 40, none() + 50));
}}\n");
    check_all("nested_contracts", &source, "2\nget 0\n7 8\nget 0\nget 2\nget 1\n40\n");
}

#[test]
fn a_broken_inner_contract_stops_the_program() {
    let dir = temp_test_dir("nested_contracts_bad");
    for (name, source, message) in [
        ("shifted", "fn f(q: int, i: int) requires get(q, i + 5) == q {} fn main() { f(none(), none()); println(\"no\"); }", "'i >= 0 && i < 3' of 'get'"),
        ("swapped", "fn f(q: int, i: int) requires get(i, q) == i {} fn main() { f(none() + 3, none()); println(\"no\"); }", "'i >= 0 && i < 3' of 'get'"),
        ("element", "fn f(q: *Q, i: int, j: int) requires q != null && q.n[i + j] >= 0 {} fn main() { let q = new Q { k: 1, n: [1, 2, 3] }; f(q, none() + 2, none() + 1); println(\"no\"); }", "'i >= 0 && i < 3'"),
        ("result", "fn f(q: int) -> int ensures get(1, result + 1) == 1 { return q; } fn main() { f(none() + 2); println(\"no\"); }", "'i >= 0 && i < 3' of 'get'"),
        ("deep", "fn d(i: int) -> bool requires i < 3 { println(\"no\"); return true; }
fn c(i: int) -> bool requires d(i + 1) { return true; }
fn b(i: int) -> bool requires c(i + 1) { return true; }
fn a(i: int) -> bool requires b(i + 1) { return true; }
fn z(i: int) -> bool requires a(i + 1) { return true; }
fn main() { println(\"no\", z(none())); }", "'i < 3' of 'd'"),
    ] {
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

/// It has no end, so the checks inside of it stop after some levels.
#[test]
fn a_contract_may_call_its_own_function() {
    let source = "fn down(n: int) -> bool requires n == 0 || down(n - 1) { return n >= 0; }
fn even(n: int) -> bool requires n == 0 || odd(n - 1) { return true; }
fn odd(n: int) -> bool requires n == 0 || even(n - 1) { return true; }
fn main() { println(down(20), even(20)); }\n";
    check_all("nested_contracts_self", source, "true true\n");
}
