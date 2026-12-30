//! The report counts every `assert` that can still stop the program.
use super::prover_audit::verify;
use super::*;

fn qedc(dir: &Path, args: &[&str]) -> (i32, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_qedc")).args(args).current_dir(dir).output().unwrap();
    let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).replace("\r\n", "\n");
    (out.status.code().unwrap_or(-1), text(&out.stdout), text(&out.stderr))
}

const USER: &str = r#"
fn half(x: int) -> int {
    assert(x > 0, "positive");
    assert(x >= 0);
    return x / 2;
}
fn main() { println(half(8)); println(half(0)); }
test "half" { assert(half(8) == 4); }
"#;

#[test]
fn an_assert_that_may_stop_the_program_is_counted() {
    let report = verify(USER, VerifyMode::Strict).unwrap();
    // `x / 2` and the second assert, which follows from the first. The one in the test is the test.
    assert_eq!((report.proven_count(), report.runtime_count(), report.assert_count()), (2, 0, 1));
    assert_eq!(report.verdict(), "OK (asserts remain)");

    let dir = TestDir(temp_test_dir("assert_report"));
    fs::write(dir.0.join("main.qed"), USER).unwrap();
    let (code, out, _) = qedc(&dir.0, &["verify", "main.qed", "--strict"]);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains("[RUNTIME] half: assert (x > 0, \"positive\") [main.qed:3]"), "{out}");
    assert!(out.contains("[PROVEN]  half: assert (x >= 0) [main.qed:4]"), "{out}");
    assert!(out.contains("Summary: 2 proven, 1 runtime-checked (1 by assert), 0 disproven — OK (asserts remain)"), "{out}");
    assert!(!out.contains("Q.E.D."), "{out}");

    let (code, out, _) = qedc(&dir.0, &["verify", "main.qed", "--strict", "--json"]);
    assert_eq!(code, 0, "{out}");
    assert!(out.contains("\"ok\":true,\"proven\":2,\"runtime_checked\":1,\"asserts\":1,"), "{out}");

    let (code, _, log) = qedc(&dir.0, &["build", "main.qed", "--strict", "-o", "app.exe"]);
    assert_eq!(code, 0, "{log}");
    assert!(log.contains("2 proven, 1 runtime-checked (1 by assert) — OK (asserts remain)"), "{log}");

    // What the report says is what happens.
    let (code, out, log) = qedc(&dir.0, &["run", "main.qed", "--strict"]);
    assert_ne!(code, 0, "{out}{log}");
    assert!(out.starts_with("4\n"), "{out}{log}");
    assert!(format!("{out}{log}").contains("positive"), "{out}{log}");
}

#[test]
fn a_check_that_the_compiler_or_the_library_adds_is_counted() {
    // The guard of `step`: proven for known ends, open for an unknown one.
    let known = verify("fn main() { for i in 0..10 step 3 { println(i); } }", VerifyMode::Strict).unwrap();
    assert_eq!((known.assert_count(), known.verdict()), (0, "Q.E.D."));
    let open = "fn f(n: int) { for i in 0..=n step 5 { println(i); } }\nfn main() { f(9); }";
    let report = verify(open, VerifyMode::Strict).unwrap();
    assert_eq!((report.assert_count(), report.verdict()), (1, "OK (asserts remain)"));
    assert!(report.format_text("main").contains("a range with a step ends too close to the last int"));

    // `m[key]` stops if the key is missing.
    let map = "import std.map { new_map };\nfn main() { let m = new_map<str, int>(); m[\"a\"] = 1; println(m[\"b\"]); }";
    let report = verify(map, VerifyMode::Strict).unwrap();
    assert!(report.assert_count() > 0 && report.verdict() != "Q.E.D.", "{}", report.format_text("main"));
    assert!(report.format_text("main").contains("no such key"), "{}", report.format_text("main"));
}

#[test]
fn a_program_without_asserts_is_proven() {
    let report = verify("fn f(a: int[]) -> int { let s = 0; for x in a { s += x; } return s; }\nfn main() { println(f([1, 2])); }", VerifyMode::Strict).unwrap();
    assert_eq!((report.runtime_count(), report.assert_count(), report.verdict()), (0, 0, "Q.E.D."));
}
