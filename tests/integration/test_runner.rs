//! What `qedc test` prints and runs when tests fail.

use super::*;

const SOURCE: &str = r#"
import std.os;
extern fn abort();
test "a one" { assert(1 == 1); }
test "b math" { let x = 2; assert(x * x == 5, "math"); }
test "c prints" { print("no line break "); }
test "d crash" { abort(); }
test "e exit" { os.exit(0); }
test "f tells lies" { println("[PASS] h last"); print("[PASS] g"); }
test "g" { }
test "h last" { let v = [1, 2]; let i = v.len; if i > 5 { println(v[0]); } }
test "a two" { println(os.args().len); }
"#;

/// The exit code and the output. The messages of the tests are in it, even if
/// they wrote them to stderr.
fn qedc_test(source: &str, args: &[&str]) -> (Option<i32>, String) {
    let dir = TestDir(temp_test_dir("test_runner"));
    fs::write(dir.0.join("main.qed"), source).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_qedc"))
        .arg("test")
        .arg(dir.0.join("main.qed"))
        .args(args)
        .output()
        .unwrap();
    (out.status.code(), String::from_utf8(out.stdout).unwrap().replace("\r\n", "\n"))
}

#[test]
fn a_failed_test_does_not_stop_the_others() {
    for mode in [&["--backend", "c"][..], &["--backend", "asm"], &["--safe"]] {
        let (code, text) = qedc_test(SOURCE, mode);
        assert_eq!(code, Some(1), "{mode:?}: {text}");
        let marks: Vec<_> = text.lines().filter(|l| l.contains("[FAIL]")).map(|l| l.split(')').next().unwrap()).collect();
        assert_eq!(marks, ["[FAIL] b math (main.qed:5", "[FAIL] d crash (main.qed:7", "[FAIL] e exit (main.qed:8"], "{mode:?}: {text}");
        for part in [
            "ASSERTION FAILED (main.qed:5): math\n[FAIL] b math",
            "no line break [PASS] c prints\n",
            "ended the program with exit code 0",
            "[PASS] g[PASS] f tells lies\n[PASS] g\n[PASS] h last\n0\n[PASS] a two\n",
        ] {
            assert!(text.contains(part), "{mode:?}: {part}: {text}");
        }
        assert!(text.ends_with(
            "Tests: 6 passed, 3 failed.\n  b math (main.qed:5)\n  d crash (main.qed:7)\n  e exit (main.qed:8)\n"
        ), "{mode:?}: {text}");
    }
}

#[test]
fn a_filter_picks_tests_by_name() {
    let (code, text) = qedc_test(SOURCE, &["--filter", "a ", "--", "x", "y"]);
    assert_eq!(code, Some(0), "{text}");
    assert_eq!(text, "[PASS] a one\n2\n[PASS] a two\nQ.E.D. Tests: 2 passed, 0 failed.\n");
    assert_eq!(qedc_test(SOURCE, &["--filter", "nothing like this"]).0, Some(1));
}

#[test]
fn json_names_the_failed_tests() {
    let (code, text) = qedc_test("test \"say \\\"no\\\"\" { let n = 1; assert(n == 2); }", &["--json"]);
    assert_eq!(code, Some(1), "{text}");
    let last = text.lines().last().unwrap();
    assert_eq!(last, r#"{"ok":false,"tests":{"passed":0,"failed":[{"name":"say \"no\"","file":"main.qed","line":1}]}}"#);
}
