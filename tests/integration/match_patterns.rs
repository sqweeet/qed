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
    assert_eq!(out, "other\ngreen\nother\n");
    assert!(String::from_utf8_lossy(&run.stderr).contains("not one of its variants"), "{run:?}");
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

/// Ends with a sign or an operator were not checked, so those arms never ran.
#[test]
fn an_empty_range_of_any_numbers_is_an_error() {
    let verify = |ty: &str, pattern: &str| {
        let dir = TestDir(temp_test_dir("empty_ranges"));
        let path = dir.0.join("main.qed");
        fs::write(&path, format!("const LO: {ty} = 5;\nconst HI: {ty} = 3;\n\
fn main() {{ let x: {ty} = 5; println(match (x, 1) {{ ({pattern}, _) => 1, _ => 2 }}, match x {{ {pattern} => 1, _ => 2 }}); }}")).unwrap();
        qed::verify_file(&path, VerifyMode::Hybrid, true).map(drop)
    };
    for ty in ["int", "i8", "i32"] {
        for pattern in ["-5..-7", "-5..-5", "-1..=-2", "(0-3)..-4", "LO..HI", "LO..5", "5..3"] {
            let error = verify(ty, pattern).expect_err(pattern);
            assert!(error.code == "E0319" && error.message.contains("range is empty"), "{ty} {pattern}: {error}");
        }
        for pattern in ["-5..=-5", "-7..-5", "HI..LO", "LO..=5"] {
            verify(ty, pattern).unwrap_or_else(|error| panic!("{ty} {pattern}: {error}"));
        }
    }
    let error = verify("u64", "18446744073709551615..9223372036854775808").unwrap_err();
    assert!(error.message.contains("range is empty"), "{error}");
    verify("u64", "5..18446744073709551615").unwrap();
}

/// A pattern of `Option`, `Result` or another enum on a value that is always
/// there names both types. It used to say that the new name is undefined.
#[test]
fn a_variant_pattern_on_another_type_names_both_types() {
    const SETUP: &str = r#"
import std.vec { Vec, new_vec };
enum Token { Number(int), End }
fn load() -> str { return "x"; }
fn nothing() { }
"#;
    let some = |ty: &str| format!("'Some(x)' is a pattern for 'Option', but this value has the type '{ty}'");
    for (body, text, hint) in [
        ("let Ok(text) = load() else { return; }; println(text);", "'Ok(text)' is a pattern for 'Result', but this value has the type 'str'".to_string(), "let text = ...;"),
        ("let v = new_vec<int>(); while let Some(job) = v.pop() { println(job); }", "'Some(job)' is a pattern for 'Option', but this value has the type 'int'".to_string(), "while v.len > 0 { let job = v.pop(); ... }"),
        ("if let Some(x) = [1, 2] { println(x); }", some("int[]"), "let x = ...;"),
        ("if let Some(x) = 1.5 { println(x); }", some("float"), "let x = ...;"),
        ("if let Some(x) = nothing() { println(x); }", some("void"), "returns nothing"),
        ("match load() { Some(x) => { println(x); } _ => { } }", some("str"), "let x = ...;"),
        ("match (1, 2) { (Some(x), _) => { println(x); } _ => { } }", some("int"), "let x = ...;"),
        ("match 5 { None => { } _ => { } }", "'None' is a pattern for 'Option', but this value has the type 'int'".to_string(), "no pattern is needed"),
        ("if let Token.Number(n) = 5 { println(n); }", "'Token.Number(n)' is a pattern for 'Token', but this value has the type 'int'".to_string(), "let n = ...;"),
        ("if let Some((a, b)) = load() { println(a, b); }", "'Some(...)' is a pattern for 'Option', but this value has the type 'str'".to_string(), "no pattern is needed"),
    ] {
        let dir = TestDir(temp_test_dir("variant_on_other"));
        fs::write(dir.0.join("main.qed"), format!("{SETUP}fn main() {{ {body} }}")).unwrap();
        let err = qed::verify_file(&dir.0.join("main.qed"), VerifyMode::Hybrid, true).expect_err(body);
        assert_eq!((err.code.as_ref(), err.message.as_str()), ("E0319", text.as_str()), "{body}");
        assert!(err.to_string().contains(hint), "{body}: {err}");
    }
}

/// Constants of a module are still values in a pattern.
#[test]
fn constants_in_patterns_are_still_values() {
    let dir = TestDir(temp_test_dir("constant_patterns"));
    fs::write(dir.0.join("codes.qed"), "const OK = 200;\nconst LOST = 404;\n").unwrap();
    fs::write(dir.0.join("main.qed"), r#"
import codes;
const TEN = 10;
fn name(n: int) -> str { return match n { codes.OK => "ok", codes.LOST | TEN => "other", _ => "none" }; }
fn main() { println(name(200), name(404), name(10), name(1)); }
"#).unwrap();
    assert_eq!(compile_and_run(&dir.0, "main.qed", BuildOptions::default()), (0, "ok other other none\n".into()));
}
