//! A counterexample has to be a real failure. These programs were refused with
//! values that never come up, or with values that do not fail.
use super::prover_audit::{refuses, runs, traps, verify};
use super::*;

/// The values of the first counterexample, as the error shows them.
fn counterexample(source: &str) -> String {
    let error = verify(source, VerifyMode::Hybrid).expect_err("the check fails for some input").to_string();
    let line = error.lines().find_map(|line| line.strip_prefix("counterexample: "));
    line.unwrap_or_else(|| panic!("no counterexample:\n{error}")).to_string()
}

/// The default mode, which could also leave a runtime check, reports an error.
fn breaks(code: &str, source: &str) {
    let error = verify(source, VerifyMode::Hybrid).map(|_| ()).expect_err(source);
    assert_eq!(error.code, code, "{error}");
}

#[test]
fn a_correct_program_is_never_refused_with_a_counterexample() {
    // The state in the middle of a loop, with values the loop never reaches.
    runs("replay_loop", r#"
fn count(a: int[]) -> int
    ensures result >= 0 && result <= a.len
{
    let kept = 0;
    let i = 0;
    while i < a.len {
        if a[i] != 0 { kept += 1; }
        i += 1;
    }
    return kept;
}
fn main() { println(count([4, 0, 5])); }
"#, "2\n");
    // The result of a call without a postcondition.
    runs("replay_call", r#"
fn seven() -> int { return 7; }
fn main() { let x = seven(); prove(x > 0); println(x); }
"#, "7\n");
    // One branch leaves a difference that may wrap around, the other a number.
    runs("replay_join", r#"
fn f(n: int) -> int
    requires n < 1000
{
    let x = 0 - (n - 5);
    if n <= x { x += 1; }
    for i in 0..3 invariant x != n || x == n { }
    prove(x == x);
    return x;
}
fn main() { println(f(3), f(100)); }
"#, "2 -95\n");
    // An assertion ends every run that would get to the failure.
    runs("replay_assert", r#"
fn f(n: int, m: int) -> int
    ensures result != 0
{
    for i in n..16 { assert(m > 5); }
    if n < 16 && m <= 5 { return 0; }
    return 1;
}
fn main() { println(f(3, 6)); }
"#, "1\n");
}

#[test]
fn a_false_claim_is_refused_with_small_values_that_fail() {
    let shown = counterexample("fn f(n: int) requires n > 1000 { prove(n < 2000); }\nfn main() { }");
    assert_eq!(shown, "n = 2000");
    // The values of the locals are those at the failure.
    let shown = counterexample(r#"
fn f(n: int) {
    let i = 0;
    while i < n invariant i <= 5 { i += 1; }
}
fn main() { }
"#);
    assert_eq!(shown, "n = 6, i = 6");
    // Fields and a division.
    let shown = counterexample(r#"
struct P { x: int; n: int; }
fn f(p: *P, a: int[]) requires a.len > 2 && p.n >= 0 {
    a[1] = p.n;
    let q = new P { x: p.n / 2, n: 0 };
    prove(q.x < 50);
}
fn main() { }
"#);
    assert!(shown.contains("p.n = 100"), "{shown}");
}

#[test]
fn a_claim_that_is_only_sometimes_false_keeps_its_check() {
    // The run is too long to follow, so nothing is said about it.
    traps("replay_long", r#"
fn f(n: int) {
    let i = 0;
    let odd = 0;
    while i < n { odd = 1 - odd; i += 1; }
    prove(odd == 0);
    println(odd);
}
fn main() { f(200000); f(200001); }
"#, "0\n");
}

#[test]
fn strict_mode_names_the_values_it_cannot_exclude() {
    let source = r#"
fn f(a: int[]) -> int
    ensures result >= 0
{
    let sum = 0;
    let i = 0;
    while i < a.len {
        sum = 100 - sum;
        i += 1;
    }
    return sum;
}
fn main() { }
"#;
    refuses("replay_strict", "E0401", source);
    let error = verify(source, VerifyMode::Strict).unwrap_err().to_string();
    assert!(error.contains("what is known here still allows"), "{error}");
    assert!(!error.contains("counterexample:"), "{error}");
}

#[test]
fn proven_checks_can_stay_in_the_program() {
    let dir = TestDir(temp_test_dir("keep_checks"));
    let source = "fn f(a: int[], i: int) -> int requires i >= 0 && i < a.len { return a[i]; }\nfn main() { println(f([7], 0)); }";
    fs::write(dir.0.join("main.qed"), source).unwrap();
    let size = |keep_checks| {
        let path = dir.0.join("out.s");
        let opts = BuildOptions {
            keep_checks,
            codegen: qed::backend::Codegen::Asm,
            keep_asm_path: Some(path.clone()),
            opt: OptConfig { enabled: false },
            ..Default::default()
        };
        assert_eq!(compile_and_run(&dir.0, "main.qed", opts), (0, "7\n".into()));
        fs::read_to_string(path).unwrap().lines().count()
    };
    assert!(size(true) > size(false));
}

#[test]
fn a_value_that_the_prover_forgot_is_no_counterexample() {
    // `i` is lost at the outer loop, the invariant of the inner one holds.
    runs("replay_nested", r#"
fn main() {
    let i = 0;
    let sum = 0;
    while i < 10 {
        let k = 0;
        while k < 3
            invariant i >= 0
        { sum += i; i += 1; k += 1; }
    }
    println(sum);
}
"#, "66\n");
    // The results of calls, their lengths, and a field that a call may write.
    runs("replay_results", r#"
struct Box { n: int; }
fn size(n: int) -> int { if n > 100 { return 9; } return 8; }
fn need(n: int) requires n >= 8 { println(n); }
fn make_key(n: int) -> u8[] { let k = make u8[8]; return k; }
fn last(key: u8[]) -> int requires key.len >= 8 { return key[7] as int; }
fn touch(b: *Box, times: int) { if times > 0 { touch(b, times - 1); } b.n = 9 + times; }
fn main() {
    need(size(3));
    println(last(make_key(3)));
    let b = new Box { n: 1 };
    touch(b, 2);
    need(b.n);
    prove(b.n != 1);
    let pick: fn(int) -> int = size;
    need(pick(200));
}
"#, "8\n0\n11\n9\n");
    // The same claims are real failures with other numbers.
    for body in ["need(size(3));", "let p: fn(int) -> int = size; println(p(3)); need(3);"] {
        let source = format!(
            "fn size(n: int) -> int {{ return 7; }}\nfn need(n: int) requires n >= 8 {{ println(n); }}\nfn main() {{ {body} }}"
        );
        breaks("E0402", &source);
    }
}

#[test]
fn a_failure_after_c_code_stays_an_error() {
    // The compiler cannot run C, but this fails whatever it returns.
    let source = |index| format!(
        "extern fn rand() -> i32;\nfn main() {{ let n = rand() as int; let a = make int[3]; a[{index}] = n; if n == n {{ println(1); }} }}"
    );
    breaks("E0405", &source("5"));
    runs("replay_c", &source("2"), "1\n");
}

#[test]
fn an_element_of_a_vec_follows_the_rule_of_slices() {
    let source = r#"
import std.vec;
fn at(v: *Vec<int>, i: int) -> int { return v[i]; }
fn put(v: *Vec<int>, i: int) { v[i] = 5; v[i] += 1; }
fn byte(s: str, i: int) -> int { return s[i] as int; }
fn main() {
    let v = new_vec<int>();
    v.push(4);
    put(v, 0);
    println(at(v, 0), byte("a", 0));
    println(CALL);
}
"#;
    traps("vec_at", &source.replace("CALL", "at(v, 1)"), "6 97\n");
    traps("vec_put", &source.replace("println(CALL)", "put(v, -1)"), "6 97\n");
    traps("text_at", &source.replace("CALL", "byte(\"a\", 1)"), "6 97\n");
    breaks("E0402", &source.replace("CALL", "v[3]"));
    breaks("E0402", &source.replace("CALL", "v[-1]"));
    // A call that the program spells out keeps its contract.
    breaks("E0402", "import std.vec;\nfn at(v: *Vec<int>, i: int) -> int { return v.get(i); }\nfn main() { }");
}

#[test]
fn a_counterexample_names_the_parts_of_a_tuple_as_the_language_does() {
    let source = "fn f(t: (int, int)) -> int ensures result != 7 { return t.1; }\nfn main() { println(f((1, 2))); }";
    assert_eq!(counterexample(source), "t.1 = 7, result = 7");
}

#[test]
fn a_counterexample_shows_a_changed_parameter_once() {
    let source = r#"
struct S { b: int; a: int; d: int[]; }
let g = 0;
fn f(n: int, q: *S) -> *S
    ensures n >= q.b
{
    let c = (q.d.len + g) <= q.b;
    n += 1;
    if q.a - q.b <= n && ~q.d.len == g { n -= -1; }
    return q;
}
fn outside(s: *S, n: int) { s.a = n; s.b = n; g = n; }
fn main() { let made = new S { a: 0, b: 0, d: make int[0] }; }
"#;
    assert_eq!(counterexample(source), "n = -1, q.b = 0");
}

/// The loop checks its invariant twice at one place. `n = 0` passes the first
/// time and fails the second, so it says nothing about the entry.
#[test]
fn a_counterexample_for_an_invariant_is_about_the_right_check() {
    let entry = r#"
fn f(n: int) {
    let i = 3;
    while i < 4 invariant n != 5 { n += 5; i += 1; }
}
fn main() { f(1); }
"#;
    assert!(counterexample(entry).contains("n = 5"), "{}", counterexample(entry));
    let kept = r#"
fn f(n: int) requires n >= 0 {
    let i = 0;
    while i < n invariant i < 1 { i += 1; }
}
fn main() { f(0); }
"#;
    let text = verify(kept, VerifyMode::Hybrid).unwrap_err().to_string();
    assert!(text.contains("invariant (preserved)"), "{text}");
    assert_eq!(counterexample(kept), "n = 1, i = 1");
}
