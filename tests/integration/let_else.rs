//! `let Some(x) = value else { return; };`

use super::backend_audit::check_all;
use super::memory_audit::{rejected, runs};

const HEAD: &str = r#"
struct Row { own city: str; n: int; }
enum Shape { Dot, Line(int), Box(int) }
fn find(i: int) -> Option<Row> { if i % 2 == 0 { return Some(Row { city: f"c{i}", n: i }); } return None; }
fn load(i: int) -> Result<int, str> { if i > 1 { return Ok(i); } return Err(f"bad {i}"); }
"#;

#[test]
fn the_rest_of_the_block_has_the_variables() {
    let source = format!("{HEAD}{}", r#"
fn show(i: int) -> str {
    let Some(r) = find(i) else { return "none"; };
    r.city = r.city + "!";
    let Ok(n) = load(i) else { return "low " + r.city; }
    return f"{r.city} {n}";
}
fn size(s: Shape) -> int { let Shape.Line(n) = s else { return 0; }; return n; }
fn is_flat(s: Shape) -> bool { let Shape.Dot | Shape.Line(_) = s else { return false; }; return true; }
fn pick(o: Option<int>) -> int {
    return if o != None { let Some(x) = o else { return -1; }; let y = x * 2; y + 1 } else { 0 };
}
fn main() {
    for i in 0..4 { println(show(i)); }
    for i in 0..6 { let Some(r) = find(i) else { continue; }; if r.n > 3 { break; } println(r.city); }
    { let Ok(n) = load(7) else { return; }; println(n); }
    println(size(Shape.Dot), size(Shape.Line(3)), is_flat(Shape.Line(3)), is_flat(Shape.Box(4)), pick(Some(4)), pick(None));
    defer println("end");
    let Err(text) = load(0) else { return; };
    println(text);
    let Some(last) = find(1) else { println("left"); return; };
    println(last.city);
}"#);
    let expected = "low c0!\nnone\nc2! 2\nnone\nc0\nc2\n7\n0 3 true false 9 0\nbad 0\nleft\nend\n";
    runs("let_else", &source, expected);
    check_all("let_else_modes", &source, expected);
}

#[test]
fn the_else_block_has_to_leave() {
    for (name, body, part) in [
        ("let_else_stays", r#"let Some(r) = find(1) else { println("no"); };"#, "this 'else' block has to leave"),
        ("let_without_else", "let Some(r) = find(1);", "needs an 'else' block"),
    ] {
        rejected(name, &format!("{HEAD}fn main() {{ {body} }}"), "E0210", &[part]);
    }
}
