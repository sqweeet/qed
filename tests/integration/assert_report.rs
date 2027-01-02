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
fn the_check_of_a_range_with_a_step_is_counted() {
    // The guard of `step`: proven for known ends, open for an unknown one.
    let known = verify("fn main() { for i in 0..10 step 3 { println(i); } }", VerifyMode::Strict).unwrap();
    assert_eq!((known.assert_count(), known.verdict()), (0, "Q.E.D."));
    let open = "fn f(n: int) { for i in 0..=n step 5 { println(i); } }\nfn main() { f(9); }";
    let report = verify(open, VerifyMode::Strict).unwrap();
    assert_eq!((report.assert_count(), report.verdict()), (1, "OK (asserts remain)"));
    assert!(report.format_text("main").contains("a range with a step ends too close to the last int"));
}

/// Asserts in the library do not take `Q.E.D.` away, but the report names them.
#[test]
fn library_checks_have_a_line_of_their_own() {
    let map = "fn main() { let m = new_map<str, int>(); m[\"a\"] = 1; println(m[\"b\"]); }\n";
    let report = verify(map, VerifyMode::Strict).unwrap();
    let count = report.library_check_count();
    assert!(count > 0);
    assert_eq!((report.runtime_count(), report.assert_count(), report.verdict()), (0, 0, "Q.E.D."));
    let text = report.format_text("main");
    assert!(text.contains("[LIBRARY] map.Map<str, int>.position: assert (i >= 0, \"Map.at: no such key\")"), "{text}");
    let line = format!(" — Q.E.D.\n  {count} checks inside the standard library stay at run time\n");
    assert!(text.ends_with(&line), "{text}");

    let dir = TestDir(temp_test_dir("library_report"));
    fs::write(dir.0.join("main.qed"), map).unwrap();
    let (code, out, _) = qedc(&dir.0, &["verify", "main.qed", "--strict", "--json"]);
    assert_eq!(code, 0, "{out}");
    let counts = format!("\"runtime_checked\":0,\"asserts\":0,\"library_checks\":{count},\"disproven\":0,");
    assert!(out.contains(&counts) && out.contains("\"status\":\"library_check\""), "{out}");
    let (code, _, log) = qedc(&dir.0, &["build", "main.qed", "-o", "app.exe"]);
    assert_eq!(code, 0, "{log}");
    assert!(log.ends_with(&line), "{log}");
    // The check is real: the key is missing.
    let (code, out, log) = qedc(&dir.0, &["run", "main.qed", "--strict"]);
    assert!(code != 0 && format!("{out}{log}").contains("no such key"), "{out}{log}");
}

/// No assert of the program may hide behind the library.
#[test]
fn asserts_of_the_program_still_count_next_to_the_library() {
    let key = r#"
struct K { n: int; }
impl K {
    fn equals(self, o: K) -> bool { assert(o.n < 9, "mine"); return self.n == o.n; }
    fn hash(self) -> int { return 1; }
}
fn main() { let m = new_map<K, int>(); m[K { n: 1 }] = 1; println(m.len); }
"#;
    let closure = r#"
fn main() { let k = 2; println([1].map(fn(x: int) -> int { assert(x < 9, "mine"); return x * k; })); }
"#;
    for source in [key, closure] {
        let report = verify(source, VerifyMode::Strict).unwrap();
        let text = report.format_text("main");
        assert_eq!((report.assert_count(), report.verdict()), (1, "OK (asserts remain)"), "{text}");
        assert!(report.library_check_count() > 0 && text.contains("\"mine\") [main.qed:"), "{text}");
    }

    // Only the directory of the library counts, not one with the same name.
    let dir = TestDir(temp_test_dir("own_std"));
    fs::create_dir(dir.0.join("std")).unwrap();
    fs::write(dir.0.join("std/vec.qed"), "fn f(x: int) -> int { assert(x > 0); return x; }\n").unwrap();
    fs::write(dir.0.join("main.qed"), "import \"std/vec.qed\" as mine;\nfn main() { println(mine.f(1)); }\n").unwrap();
    fs::write(dir.0.join("std/main.qed"), "fn main() { let n = 1; for i in 0..3 { n += i; } assert(n * n > 3); }\n").unwrap();
    for entry in ["main.qed", "std/main.qed"] {
        let report = qed::verify_file(&dir.0.join(entry), VerifyMode::Strict, true).unwrap();
        assert_eq!((report.assert_count(), report.library_check_count()), (1, 0), "{}", report.format_text(entry));
    }
}

/// A moved closure stops its caller: the library or the program.
#[test]
fn a_closure_that_only_the_library_calls_is_its_check() {
    let library = "fn main() { let k = 2; println([1, 2].map(fn(x: int) -> int => x * k)); }";
    let report = verify(library, VerifyMode::Strict).unwrap();
    let text = report.format_text("main");
    assert_eq!((report.assert_count(), report.verdict()), (0, "Q.E.D."), "{text}");
    assert!(text.contains("[LIBRARY] <closure(int) -> int>: assert (this closure was moved away)"), "{text}");

    let own = "fn twice(f: closure(int) -> int) -> int { return f(f(1)); }\n\
        fn main() { let k = 2; println(twice(fn(x: int) -> int => x * k), [1].map(fn(x: int) -> int => x * k)); }";
    let report = verify(own, VerifyMode::Strict).unwrap();
    assert_eq!((report.assert_count(), report.verdict()), (1, "OK (asserts remain)"), "{}", report.format_text("main"));
}

/// `panic` stops the program like an `assert`.
#[test]
fn a_panic_counts_where_it_is_written() {
    let own = "fn f(x: int) -> int { if x < 0 { panic(\"negative\"); } return x; }\nfn main() { println(f(1)); }";
    let report = verify(own, VerifyMode::Strict).unwrap();
    let text = report.format_text("main");
    assert_eq!((report.assert_count(), report.verdict()), (1, "OK (asserts remain)"), "{text}");
    assert!(text.contains("[RUNTIME] f: panic (\"negative\") [main.qed:1]"), "{text}");
    let never = own.replace("if x < 0", "if x < 0 && x > 5");
    assert_eq!(verify(&never, VerifyMode::Strict).unwrap().verdict(), "Q.E.D.");
}

/// `unwrap()` and `expect()` name the line of the caller when they stop, so
/// each call in the program is an open check of the program at that line.
#[test]
fn unwrap_is_a_check_of_the_program_that_calls_it() {
    let certain = "fn main() {\n    let o: Option<int> = Option.None;\n    println(o.unwrap());\n}\n";
    let dir = TestDir(temp_test_dir("unwrap_report"));
    fs::write(dir.0.join("main.qed"), certain).unwrap();
    let (code, out, _) = qedc(&dir.0, &["verify", "main.qed", "--strict"]);
    assert!(code == 0 && out.contains("[RUNTIME] main: unwrap (the value is not None) [main.qed:3]"), "{out}");
    assert!(out.contains("1 runtime-checked (1 by assert), 0 disproven — OK (asserts remain)"), "{out}");
    assert!(out.contains(": panic (\"unwrap of None\") [option.qed:"), "{out}");
    let (_, out, _) = qedc(&dir.0, &["verify", "main.qed", "--json"]);
    assert!(out.contains("\"runtime_checked\":1,\"asserts\":1,"), "{out}");
    let (code, out, log) = qedc(&dir.0, &["run", "main.qed"]);
    assert!(code == 1 && format!("{out}{log}").contains("PANIC (main.qed:3): unwrap of None"), "{out}{log}");

    let find = "fn o(x: int) -> Option<int> { if x < 0 { return None; } return Some(x); }\n";
    let cases = [
        // Each call counts, also two on one line and one inside of another.
        ("fn main() { println(o(1).unwrap() + o(2).expect(\"two\")); }", 2),
        ("fn main() { println(Some(Some(1)).unwrap().unwrap(), o(o(1).unwrap()).unwrap()); }", 4),
        ("fn r(x: int) -> Result<int, str> { return Ok(x); }\nfn main() { println(r(1).unwrap(), r(2).expect(\"r\")); }", 2),
        // Functions that the library calls belong to the program.
        ("fn main() { let k = 2; println([1].map(fn(x: int) -> int => o(x).unwrap() * k)); }", 1),
        ("fn f(g: fn(int) -> int) -> int { return g(1); }\nfn main() { println(f(fn(x: int) -> int => o(x).unwrap())); }", 1),
        // A generic function has an entry for each type, like its other checks.
        ("fn get<T>(own v: Option<T>) -> T { return (move v).unwrap(); }\nfn main() { println(get(o(1)), get(Some(\"a\"))); }", 2),
        ("let g: int = o(1).unwrap();\nfn main() { println(g); }", 1),
        ("fn main() { defer println(o(1).unwrap()); if o(2) == None { return; } println(1); }", 1),
        // Nothing tries to prove it, so a test before the call does not help.
        ("fn main() { let v = o(1); if v.is_some() { println(v.unwrap()); } }", 1),
        // Not the one of the library, not called, or a test.
        ("struct B { n: int; }\nimpl B { fn unwrap(self) -> int { return self.n; } }\nfn main() { println(B { n: 1 }.unwrap(), o(1)); }", 0),
        ("fn main() { println(o(1).get_or(0), o(2).unwrap_or(3)); }", 0),
        ("test \"t\" { assert(o(1).unwrap() == 1); }\nfn main() { println(o(1)); }", 0),
    ];
    for (source, count) in cases {
        let report = verify(&format!("{find}{source}"), VerifyMode::Strict).unwrap();
        let verdict = if count == 0 { "Q.E.D." } else { "OK (asserts remain)" };
        assert_eq!((report.assert_count(), report.verdict()), (count, verdict), "{source}\n{}", report.format_text("main"));
    }
}

/// A `defer` runs on every way out: one entry, and open if one way leaves it open.
#[test]
fn an_assert_in_a_defer_is_one_entry() {
    let source = "fn f(x: int) { defer assert(x > 0); if x > 5 { return; } println(x); }\nfn main() { f(1); }";
    let report = verify(source, VerifyMode::Strict).unwrap();
    assert_eq!((report.assert_count(), report.verdict()), (1, "OK (asserts remain)"), "{}", report.format_text("main"));
}

#[test]
fn a_program_without_asserts_is_proven() {
    let report = verify("fn f(a: int[]) -> int { let s = 0; for x in a { s += x; } return s; }\nfn main() { println(f([1, 2])); }", VerifyMode::Strict).unwrap();
    assert_eq!((report.runtime_count(), report.assert_count(), report.verdict()), (0, 0, "Q.E.D."));
}
