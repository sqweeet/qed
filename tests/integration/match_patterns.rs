//! Alternatives and ranges in `match`.

use super::*;

const PRELUDE: &str = r#"
enum Color { Red, Green, Blue }
enum Shape { Dot, Empty, Circle(float), Label(str) }
fn kind(c: u8) -> str {
    return match c {
        'a'..='z' | 'A'..='Z' | '_' => "letter",
        '0'..='9' => "digit",
        ' ' | '\t' => "space",
        _ => "other",
    };
}
fn size(n: int) -> str {
    match n {
        -10..0 => { return "negative"; }
        0 => { return "zero"; }
        1 | 2 | 3 => { return "few"; }
        4..=9 => { return "some"; }
        (16 | 1) => { return "flags"; }
        _ => { return "many"; }
    }
}
"#;

#[test]
fn arms_take_alternatives_and_ranges() {
    backend_audit::check_all("match_patterns", &(PRELUDE.to_string() + r#"
fn main() {
    for c in "aZ_7 !" { print(kind(c), ""); }
    println();
    for n in [-11, -10, -1, 0, 1, 3, 4, 9, 10, 17] { print(size(n), ""); }
    println();
    for c in [Color.Red, Color.Green, Color.Blue] {
        print(match c { Color.Red | Color.Blue => "warm", Color.Green => "cold" }, "");
    }
    let shapes: Shape[] = [Shape.Dot, Shape.Circle(1.5), Shape.Empty];
    for s in shapes {
        match s {
            Shape.Dot | Shape.Empty => { print("nothing "); }
            Shape.Circle(_) | Shape.Label(_) => { print("something "); }
        }
    }
    println(match "no" { "yes" | "y" => 1, "no" | "n" => 0, _ => -1 });
}
"#), "letter letter letter digit space other \nmany negative negative zero few few some some many flags \nwarm cold warm nothing something nothing 0\n");
}

/// A number cast to an enum may be no variant at all.
#[test]
fn a_last_arm_with_alternatives_is_checked() {
    let dir = TestDir(temp_test_dir("open_alternatives"));
    let path = dir.0.join("main.qed");
    fs::write(&path, r#"
enum Color { Red, Green = 5, Blue }
fn name(c: Color) -> str { return match c { Color.Green => "green", Color.Red | Color.Blue => "other" }; }
fn main() { for n in [0, 5, 6, 3] { println(name(n as Color)); } }
"#).unwrap();
    let run = Command::new(env!("CARGO_BIN_EXE_qedc")).arg("run").arg(&path).output().unwrap();
    let out = String::from_utf8_lossy(&run.stdout).replace("\r\n", "\n");
    assert!(!run.status.success() && out.starts_with("other\ngreen\nother\n"), "{out}");
    assert!(out.contains("not one of its variants"), "{out}");
}

#[test]
fn wrong_patterns_are_errors() {
    for (body, code, text) in [
        ("match 3 { 1 | 2 => { } 2 => { } _ => { } }", "E0319", "already takes this value"),
        ("match 3 { 5..2 => { } _ => { } }", "E0319", "range is empty"),
        ("match 3 { 5..5 => { } _ => { } }", "E0319", "range is empty"),
        ("match \"a\" { \"a\"..\"b\" => { } _ => { } }", "E0319", "a range cannot match 'str'"),
        ("match Color.Red { Color.Red | Color.Red => { } _ => { } }", "E0319", "already takes this value"),
        ("match Color.Red { Color.Red | Color.Blue => { } }", "E0319", "missing variant(s): Green"),
        ("let s: Shape = Shape.Dot; match s { Shape.Circle(r) | Shape.Dot => { } _ => { } }", "E0318", "cannot name a payload"),
        ("let s: Shape = Shape.Dot; match s { Shape.Circle(_) | Shape.Dot => { } }", "E0319", "missing variant(s): Empty, Label"),
        ("let s: Shape = Shape.Dot; match s { Shape.Dot..Shape.Empty => { } _ => { } }", "E0319", "a range cannot match 'Shape'"),
    ] {
        let dir = TestDir(temp_test_dir("wrong_patterns"));
        fs::write(dir.0.join("main.qed"), format!("{PRELUDE}fn main() {{ {body} }}")).unwrap();
        let err = qed::verify_file(&dir.0.join("main.qed"), VerifyMode::Hybrid, true).expect_err(body);
        assert_eq!(err.code, code, "{body}: {err}");
        assert!(err.message.contains(text), "{body}: {err}");
    }
}
