//! `Option`, `Vec` and the rest of the prelude need no import.
use super::*;
use backend_audit::check_all;

#[test]
fn common_names_need_no_import() {
    check_all("prelude", r#"
enum Mine { None, Ok, Other(int) }
struct S { name: str; Ok: int; }
fn half(n: int) -> Option<int> { return if n % 2 == 0 { Some(n / 2) } else { None }; }
fn parse(s: str) -> Result<int, str> { if s == "" { return Err("empty"); } return Ok(s.len); }
fn all() -> Result<int, str> { let a = parse("abc")?; return Ok(a + parse("")?); }
fn main() {
    let v = new_vec<int>(); v.push(4); v.push(5);
    for x in v { match half(x) { Some(h) => println("half", h), None => println("odd") } }
    let m = new_map<str, int>(); m["a"] = 1;
    let seen = new_set<int>(); seen.insert(3);
    let text = new_strbuf(); text.append("x"); text.append_int(1);
    println(m, v, seen.contains(3), text.to_str());
    println(f"{Some(3)} {half(3)}", Mine.None, Mine.Ok);
    if let Err(e) = all() { println(e); }
    if let None = half(1) { println("none"); }
    let s = S { name: "n", Ok: 3 };
    println(s.Ok, Some(Some("x")));
}
"#, "half 2\nodd\n{\"a\": 1} [4, 5] true x1\nSome(3) None None Ok\nempty\nnone\n3 Some(Some(\"x\"))\n");
}

#[test]
fn own_names_come_first() {
    check_all("prelude_own", r#"
enum Option<T> { Some(T), None, Unknown }
struct Vec { x: int; y: int; }
const None = 7;
fn Ok(n: int) -> int { return n + 1; }
fn main() {
    let v = Vec { x: 1, y: 2 };
    let o = Some(v.y);
    match o { Some(n) => println(n), Option.None => println("none"), Option.Unknown => println("unknown") }
    println(None, Ok(1));
}
"#, "2\n7 2\n");
}

#[test]
fn an_arm_of_one_statement_ends_with_a_comma() {
    check_all("arm_commas", r#"
fn sign(n: int) -> str { match n { 0 => return "zero", -9..0 => return "minus", _ => return "plus" } }
fn main() {
    let sum = 0;
    for i in 0..6 { match i { 0 => continue, 4 => break, 1 | 2 => sum += i, _ => { sum += 10; } } }
    match sum { 13 => println("ok"); _ => println(sum) }
    println(sign(0), sign(-1), sign(5));
}
"#, "ok\nzero minus plus\n");
    let dir = TestDir(temp_test_dir("arm_block"));
    let path = dir.0.join("main.qed");
    fs::write(&path, "fn main() { match 1 { 1 => if true { println(1) }, _ => println(2) } }\n").unwrap();
    let error = qed::verify_file(&path, VerifyMode::Hybrid, true).map(|_| ()).unwrap_err().to_string();
    assert!(error.contains("expected ';' after expression"), "{error}");
}
