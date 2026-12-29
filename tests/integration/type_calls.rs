//! Calls on a type name: variants without a type from the context, methods
//! without `self`, and `Result<void, E>`.

use super::*;

const PRELUDE: &str = r#"
import std.option { Option };
import std.result { Result };
struct Pt { x: int; y: int; }
impl Pt {
    fn origin() -> *Pt { return new Pt { x: 0, y: 0 }; }
    fn at(x: int, y: int = 5) -> *Pt { return new Pt { x: x, y: y }; }
    fn sum(self) -> int { return self.x + self.y; }
}
enum Color { Red, Green }
impl Color {
    fn parse(s: str) -> Option<Color> {
        return match s { "red" => Option.Some(Color.Red), "green" => Option.Some(Color.Green), _ => Option.None };
    }
}
enum Shape { Dot, Circle(float) }
impl Shape { fn unit() -> Shape { return Shape.Circle(1); } }
fn check(n: int) -> Result<void, str> {
    if n < 0 { return Result.Err("negative" + "!"); }
    return Result.Ok;
}
fn twice(n: int) -> Result<int, str> {
    check(n)?;
    return Result.Ok(n * 2);
}
fn id<T>(own x: T) -> T { return x; }
"#;

#[test]
fn variants_and_static_methods_need_no_annotation() {
    backend_audit::check_all("type_calls", &(PRELUDE.to_string() + r#"
fn main() {
    let o = Option.Some(1);
    println(o.unwrap_or(3), Option.Some("a" + "b").get_or("x"), id(Option.Some(7)).is_some());
    let nested = Option.Some(Option.Some(2.5));
    match nested { Option.Some(inner) => { println(inner.get_or(0)); } Option.None => { } }
    let p = Option.Some(Pt.at(3));
    match p { Option.Some(p) => { println(p.sum()); } Option.None => { } }
    println(Pt.origin().sum(), Pt.at(3, 4).sum(), Color.parse("green").is_some(), Color.parse("x").is_some());
    match Shape.unit() { Shape.Circle(r) => { println(r); } Shape.Dot => { } }
    let circle = Shape.Circle(2);
    circle = Shape.Dot;
    match check(-1) { Result.Ok => { println("ok"); } Result.Err(e) => { println(e); } }
    println(check(1).is_ok(), twice(4).unwrap_or(0), twice(-4).unwrap_or(0));
    let done: Result<void, str> = Result.Ok();
    println(done.is_err());
}
"#), "1 ab true\n2.5\n8\n0 7 true false\n1\nnegative!\ntrue 8 0\nfalse\n");
}

#[test]
fn wrong_calls_on_types_are_errors() {
    for (body, code, text) in [
        ("let r = Result.Ok(1);", "E0322", "cannot tell the type 'E' of 'Result<T, E>'"),
        ("let r = Option.None;", "E0322", "cannot tell the type 'T' of 'Option<T>'"),
        ("let r = Option.Sme(1);", "E0313", "enum 'Option' has no variant 'Sme'"),
        ("check(1);", "E0325", "may hold an error"),
        ("let p = Pt.origin(); p.origin();", "E0317", "has no 'self'"),
        ("println(Pt.sum());", "E0317", "needs an object"),
        ("println(Pt.nope());", "E0317", "struct 'Pt' has no method 'nope'"),
        ("let s = Shape.Circle(1, 2);", "E0318", "at most one payload"),
        ("let s = Shape.Dot(1);", "E0318", "does not take a payload"),
    ] {
        let dir = TestDir(temp_test_dir("type_call_errors"));
        fs::write(dir.0.join("main.qed"), format!("{PRELUDE}fn main() {{ {body} }}")).unwrap();
        let err = qed::verify_file(&dir.0.join("main.qed"), VerifyMode::Hybrid, true).expect_err(body);
        assert_eq!(err.code, code, "{body}: {err}");
        assert!(err.message.contains(text), "{body}: {err}");
    }
}
