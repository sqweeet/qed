//! What a program and its author can ask of the prover: `strict fn`, the
//! missing fact of an unproven check, the list of asserts and `--facts`.
use super::prover_audit::{refuses, runs, verify};
use super::*;

fn qedc(source: &str, args: &[&str]) -> (bool, String) {
    let dir = TestDir(temp_test_dir("prover_control"));
    fs::write(dir.0.join("main.qed"), source).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_qedc")).current_dir(&dir.0).arg("verify").arg("main.qed").args(args).output().unwrap();
    (out.status.success(), String::from_utf8(out.stdout).unwrap() + &String::from_utf8(out.stderr).unwrap())
}

/// The default mode refuses the program for something in a `strict fn`.
fn insists(name: &str, code: &str, source: &str) {
    let error = verify(source, VerifyMode::Hybrid).expect_err(name);
    assert_eq!(error.code, code, "{name}: {error}");
    let lenient = source.replace("strict fn", "fn");
    let report = verify(&lenient, VerifyMode::Hybrid).unwrap_or_else(|e| panic!("{name}: {e}"));
    assert!(report.runtime_count() > 0, "{name}");
}

#[test]
fn a_strict_function_leaves_nothing_to_run_time() {
    insists("function", "E0405", r#"
strict fn at(a: int[], i: int) -> int { if i < 0 { return 0; } return a[i]; }
fn main() { let a = make int[3]; println(at(a, 1)); }
"#);
    insists("method", "E0405", r#"
struct Row { cells: int[]; }
impl Row {
    fn first(self) -> int { if self.cells.len > 0 { return self.cells[0]; } return 0; }
    strict fn at(self, i: int) -> int { if i < 0 { return 0; } return self.cells[i]; }
}
fn main() { let r = new Row { cells: make int[3] }; println(r.at(1) + r.first()); }
"#);
    insists("generic", "E0405", r#"
strict fn at<T>(a: T[], i: int) -> T requires a.len > 0 { if i < 0 { return a[0]; } return a[i]; }
fn main() { let a = make int[3]; println(at<int>(a, 1)); }
"#);
    insists("closure", "E0405", r#"
strict fn pick(a: int[], i: int) -> int {
    let at = fn(k: int) -> int { if k < 0 { return 0; } let four = make int[4]; return four[k]; };
    return at(i);
}
fn main() { let a = make int[3]; println(pick(a, 1)); }
"#);
}

#[test]
fn only_the_strict_function_is_strict() {
    // The caller, a closure next to it and the names `strict` stay as they are.
    runs("strict_names", r#"
struct Mode { strict: bool; }
fn loose(a: int[], i: int) -> int { if i < 0 { return 0; } return a[i]; }
strict fn at(a: int[], i: int) -> int
    requires 0 <= i && i < a.len
{
    return a[i];
}
fn strict(strict: int) -> int { return strict + 1; }
fn main() {
    let a = make int[3];
    a[2] = 7;
    let m = Mode { strict: true };
    let f = fn(k: int) -> int { let four = make int[4]; if k < 0 { return 0; } return four[k]; };
    println(at(a, 2) + loose(a, 2) + strict(1) + f(3));
    println(m.strict);
}
"#, "16\ntrue\n");
}

#[test]
fn an_unproven_check_names_the_missing_fact() {
    let source = r#"
fn at(a: int[], i: int) -> int {
    if i < 0 { return 0; }
    return a[i];
}
fn main() { let a = make int[3]; println(at(a, 1)); }
"#;
    let (ok, out) = qedc(source, &[]);
    assert!(ok && out.contains("[main.qed:4]\n             not known here: i < a.len\n"), "{out}");
    let (ok, out) = qedc(source, &["--json"]);
    assert!(ok && out.contains(r#""missing":"i < a.len""#), "{out}");
    // Here no values can be shown, because nothing is known of an element.
    let source = &source.replace("at(a, 1)", "at(a, a[0])").replace("if i < 0 { return 0; }", "let i = a[i & 1]; if i < 0 { return 0; }")
        .replace("-> int {\n", "-> int requires a.len > 1 {\n");
    let (ok, out) = qedc(source, &["--strict"]);
    assert!(!ok && out.contains("hint: not known here: i < a.len; "), "{out}");
}

#[test]
fn a_report_lists_the_asserts_that_proofs_rely_on() {
    let source = r#"
fn at(a: int[], i: int) -> int {
    assert(i >= 0 && i < a.len, "a \"bad\" index");
    assert(i >= 0, "known by now");
    return a[i];
}
test "at" { let a = make int[3]; assert(at(a, 1) == 0, "in a test"); }
fn main() { let a = make int[3]; println(at(a, 1)); }
"#;
    let (ok, out) = qedc(source, &["--strict"]);
    assert!(ok, "{out}");
    assert_eq!(out.matches("[RUNTIME]").count(), 1, "{out}");
    assert!(out.contains(r#"[RUNTIME] at: assert (i >= 0 && i < a.len, "a \"bad\" index") [main.qed:3]"#), "{out}");
    assert!(out.contains(r#"[PROVEN]  at: assert (i >= 0, "known by now") [main.qed:4]"#), "{out}");
    assert!(!out.contains("in a test"), "{out}");
    let (_, out) = qedc(source, &["--json"]);
    assert!(out.contains(r#""asserts":1,"library_checks":0,"#), "{out}");
    let entry = r#"{"function":"at","kind":"assert","description":"i >= 0 && i < a.len, \"a \\\"bad\\\" index\"","file":"main.qed","line":3,"status":"runtime_checked","#;
    assert!(out.contains(entry), "{out}");
}

#[test]
fn facts_show_what_is_known_in_front_of_a_line() {
    let source = r#"
fn count(a: int[], n: int) -> int
    requires n > 0
{
    let i = 0;
    let kept = 0;
    let twice = n;
    while i < a.len {
        if a[i] > n { kept += 1; }
        i += 1;
    }
    prove(kept < 0);
    return kept;
}
fn main() { let a = make int[3]; println(count(a, 1)); }
"#;
    // Also in a program with an error in the same function.
    let (ok, out) = qedc(source, &["--facts", "9"]);
    assert!(ok && out.starts_with("Known in count before line 9:\n"), "{out}");
    let facts: Vec<&str> = out.lines().map(str::trim).collect();
    for fact in ["n > 0", "i >= 0", "i < a.len", "twice == n"] {
        assert!(facts.contains(&fact), "{fact}: {out}");
    }
    let (_, out) = qedc(source, &["--facts", "main.qed:12"]);
    assert!(out.contains("a.len == i") && !out.contains("i < a.len"), "{out}");
    let (ok, out) = qedc(source, &["--facts", "9", "--json"]);
    assert!(ok && out.starts_with(r#"{"ok":true,"facts":[{"function":"count","known":["#), "{out}");
    for wrong in ["1", "900", "other.qed:9", "x", "-3", ""] {
        let (ok, out) = qedc(source, &["--facts", wrong]);
        assert!(!ok && !out.contains("panicked"), "{wrong}: {out}");
    }
}

#[test]
fn a_missing_fact_is_never_one_that_holds() {
    // The strict error stays an error, whatever its text says.
    refuses("wrapping", "E0405", r#"
fn at(a: int[], i: int) -> int
    requires i >= 0
{
    let k = i + 1;
    if k < a.len { return a[k]; }
    return 0;
}
fn main() { let a = make int[3]; println(at(a, 1)); }
"#);
}

#[test]
fn names_of_the_program_may_begin_with_two_underscores() {
    let source = r#"
fn f(__n: int, k: int) -> int {
    let __twice = __n;
    prove(__twice != 5 || k > 0);
    return __n;
}
fn main() { println(f(1, 1)); }
"#;
    let (ok, out) = qedc(source, &[]);
    assert!(!ok && out.contains("counterexample: __n = 5, k = 0, __twice = 5"), "{out}");
    let (_, out) = qedc(source, &["--facts", "4"]);
    assert!(out.contains("__twice == __n") && !out.contains("__qed_"), "{out}");
}
