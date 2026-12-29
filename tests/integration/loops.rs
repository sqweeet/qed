//! Labels, `loop`, `if let`, `while let` and the steps of ranges.
use super::*;
use backend_audit::check_all;

fn error_of(name: &str, body: &str, mode: VerifyMode) -> String {
    let dir = TestDir(temp_test_dir(name));
    let path = dir.0.join("main.qed");
    fs::write(&path, format!("fn main() {{ {body} }}\n")).unwrap();
    qed::verify_file(&path, mode, true).map(|_| ()).unwrap_err().to_string()
}

#[test]
fn a_jump_can_name_its_loop() {
    check_all("labels", r#"
fn first(n: int) -> int { loop { if n > 10 { return n; } n += 3; } }
fn main() {
    outer: for i in 0..5 { for j in 0..5 { if i * j == 6 { println(i, j); break outer; } } }
    outer: for i in 0..4 { for j in 0..4 { if j == i { continue outer; } print(i * 10 + j, ""); } println("never"); }
    println("");
    let n = 0;
    a: for i in 0..4 {
        b: while true {
            let j = 0;
            loop {
                j += 1; n += 1;
                if j == 2 { continue a; }
                if i == 3 { break a; }
                if j > 5 { break b; }
            }
        }
    }
    println(n, first(1));
    outer: for i in 0..5 { for j in 0..5 {
        let v = match i + j { 3 => break outer, 2 => { print("two "); continue outer; }, _ => i + 1 };
        print(v, "");
    } }
    println("");
    outer: for i in 0..3 {
        defer println("end", i);
        let s = f"i{i}";
        for j in 0..3 { let t = s + f"j{j}"; if j == 1 { continue outer; } if i == 2 { break outer; } println(t); }
    }
    let loop = 3; let step = 2; let outer = loop + step;
    println(outer);
}
"#, "2 3\n10 20 21 30 31 32 \n7 13\n1 1 two 2 two two \ni0j0\nend 0\ni1j0\nend 1\nend 2\n5\n");
}

#[test]
fn a_pattern_can_be_a_condition() {
    check_all("if_let", r#"
import std.option { Option };
import std.vec { Vec, new_vec };
fn half(n: int) -> Option<int> { return if n % 2 == 0 { Option.Some(n / 2) } else { Option.None }; }
fn main() {
    for n in 0..4 {
        if n == 0 { println("zero"); } else if let Option.Some(h) = half(n) { println("half", h); } else { println("odd"); }
    }
    let word = Option.Some("x" + "y");
    let size = if let Option.Some(text) = word { text.len } else { 0 };
    if let Option.None = word { println("none"); }
    let n = 40;
    while let Option.Some(h) = half(n) { n = h; }
    let list = new_vec<int>(); list.push(1); list.push(1); list.push(2);
    let i = 0;
    while let 0 | 1 = list[i] { i += 1; }
    println(size, n, i);
    if let Option.Some(text) = move word { println(text); }
}
"#, "zero\nodd\nhalf 1\nodd\n2 5 2\nxy\n");
}

#[test]
fn ranges_take_steps() {
    check_all("steps", r#"
fn primes(n: int) -> int {
    let found = 0;
    let crossed = make bool[n + 1];
    for i in 2..=n {
        if crossed[i] { continue; }
        found += 1;
        for j in i * i..=n step i { crossed[j] = true; }
    }
    return found;
}
fn show(k: int) { for i in 1..14 step k { if i == 5 { continue; } print(i, ""); } println(""); }
fn main() {
    for i in 0..10 step 3 { print(i, ""); }
    for i in 0..=9 step 3 { print(i, ""); }
    for i in 9..0 step -4 { print(i, ""); }
    for i in 8..=0 step -4 { print(i, ""); }
    for i in 5..5 step 2 { print("never"); }
    println("");
    show(4);
    let a = [1, 2, 3, 4, 5];
    let s = 0;
    for i in 0..a.len step 2 { s += a[i]; }
    for i in a.len - 1..=0 step -1 { s = s * 10 + a[i]; }
    println(s, primes(100));
    outer: for i in 0..9 step 2 { for j in 0..9 step 3 { if j > i { continue outer; } if i == 6 { break outer; } print(i + j, ""); } }
    println("");
}
"#, "0 3 6 9 0 3 6 9 9 5 1 8 4 0 \n1 9 13 \n954321 25\n0 2 4 7 \n");
}

#[test]
fn indices_with_a_step_need_no_checks() {
    let dir = TestDir(temp_test_dir("step_strict"));
    let path = dir.0.join("main.qed");
    fs::write(&path, r#"
fn odd(a: int[]) -> int { let s = 0; for i in 1..a.len step 2 { s += a[i]; } return s; }
fn back(a: int[]) -> int { let s = 0; for i in a.len - 1..=0 step -1 { s = s * 10 + a[i]; } return s; }
fn last(a: int[], x: int) -> int { let i = a.len - 1; while i >= 0 { if a[i] == x { break; } i -= 1; } return i; }
fn from(a: int[], start: int) -> int requires start >= 3 { let s = 0; let i = start; while i < a.len { s += a[i - 3]; i += 1; } return s; }
fn main() { println(odd([1, 2, 3, 4]), back([1, 2, 3]), last([1, 2, 1], 1), from([1, 2, 3, 4], 3)); }
"#).unwrap();
    let report = qed::verify_file(&path, VerifyMode::Strict, true).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(report.runtime_count(), 0);
}

#[test]
fn mistakes_in_loops_are_explained() {
    for (body, message) in [
        ("for i in 0..3 { break outer; }", "no loop around this place has the label 'outer'"),
        ("outer: for i in 0..3 { let f = fn() { for x in 0..2 { break outer; } }; f(); }", "has the label 'outer'"),
        ("outer: println(1);", "only a loop can have a label"),
        ("for i in 0..3 step 0 { println(i); }", "a range cannot have the step 0"),
        ("let k = 0 - 1; for i in 0..3 step k { println(i); }", "the step of a range must be positive"),
        ("if let 1 = 2 println(1);", "expected '{'"),
    ] {
        let error = error_of("loop_errors", body, VerifyMode::Hybrid);
        assert!(error.contains(message), "{body}\n{error}");
    }
}

/// `i` may have any value for the prover, which refuted no real call.
#[test]
fn a_counter_the_prover_lost_is_checked_at_run_time() {
    check_all("lost_counter", r#"
import std.vec { Vec, new_vec };
fn main() {
    let v = new_vec<int>(); v.push(1); v.push(2);
    let i = 0;
    while true { if v[i] == 1 { i += 1; } else { break; } }
    println(i);
}
"#, "1\n");
}
