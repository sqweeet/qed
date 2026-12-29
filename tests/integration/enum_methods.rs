//! `impl` on enums, and the methods of `Option` and `Result`.

use super::*;

#[test]
fn enums_have_methods() {
    backend_audit::check_all("enum_methods", r#"
import std.option { Option };
import std.result { Result };
import std.map { Map, new_map };
enum Color { Red, Green }
impl Color {
    fn name(self) -> str { return match self { Color.Red => "red", Color.Green => "green" }; }
    fn next(self) -> Color { return match self { Color.Red => Color.Green, Color.Green => Color.Red }; }
}
enum Shape { Dot, Circle(float), Label(str) }
impl Shape {
    fn size(self, scale: float = 1) -> float {
        return match self { Shape.Circle(r) => r * scale, Shape.Label(s) => s.len as float, Shape.Dot => 0.0 };
    }
}
struct N { v: int; }
fn text(ok: bool) -> Option<str> { if ok { return Option.Some("a" + "b"); } return Option.None; }
fn node(ok: bool) -> Option<*N> { if ok { return Option.Some(new N { v: 5 }); } return Option.None; }
fn load(ok: bool) -> Result<str, str> { if ok { return Result.Ok("c" + "d"); } return Result.Err("e" + "f"); }
fn main() {
    println(Color.Red.name(), Color.Red.next().name(), Color.Green.next().name());
    let circle: Shape = Shape.Circle(2);
    let label: Shape = Shape.Label("abc" + "d");
    println(circle.size(), circle.size(3), label.size());
    let o: Option<int> = Option.Some(3);
    println(o.is_some(), o.is_none(), o.unwrap_or(9), o.unwrap_or(9));
    println(text(true).unwrap_or("no"), text(false).unwrap_or("no"));
    println(node(true).unwrap_or(new N { v: 1 }).v, node(false).unwrap_or(new N { v: 1 }).v);
    let r = load(true);
    println(r.is_ok(), r.is_err(), load(false).is_err(), load(false).unwrap_or("none"));
    let kept = r.unwrap_or("z");
    println(kept);
    let ages = new_map<str, int>();
    ages["ann"] = 30;
    println(ages.get("ann").unwrap_or(0), ages.get("bob").unwrap_or(-1));
}
"#, "red green red\n2 6 4\ntrue false 3 3\nab no\n5 1\ntrue false true none\ncd\n30 -1\n");
}

#[test]
fn unwrap_or_takes_the_value_out() {
    for (body, code) in [
        ("let o: Option<str> = Option.Some(\"a\" + \"b\"); let s = o.unwrap_or(\"c\"); println(o.is_some());", "E0406"),
        ("let o: Option<int> = Option.Some(1); o.nothing();", "E0317"),
        ("let n = new N { v: 1 }; let o: Option<*N> = Option.None; let m = o.unwrap_or(n); free(m); println(n.v);", "E0406"),
    ] {
        let dir = TestDir(temp_test_dir("enum_method_errors"));
        let source = format!("import std.option {{ Option }};\nstruct N {{ v: int; }}\nfn main() {{ {body} }}\n");
        fs::write(dir.0.join("main.qed"), source).unwrap();
        let err = qed::verify_file(&dir.0.join("main.qed"), VerifyMode::Hybrid, true).expect_err(body);
        assert_eq!(err.code, code, "{body}: {err}");
    }
}
