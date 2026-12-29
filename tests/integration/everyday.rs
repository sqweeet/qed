//! Small everyday syntax: `m[key]`, loops with two variables, `0..=n`, `%=`,
//! and mistakes that used to pass without a word.

use super::*;
use backend_audit::check_all;

const PRELUDE: &str = r#"
import std.map { Map, new_map };
import std.vec { Vec, new_vec };
import std.result { Result };
import std.option { Option };
struct N { own s: str; }
struct P { x: int; }
struct Bag { own m: *Map<str, int>; own names: *Map<int, str>; }
enum C { Red, Green = 300 }
fn mk() -> *Map<str, int> { let m = new_map<str, int>(); m["one"] = 1; m["two"] = 2; return m; }
fn say(n: int) -> int { print(n, ""); return n; }
fn key(s: str) -> str { print(s, ""); return s + "!"; }
fn node(s: str) -> *N { return new N { s: s + "" }; }
fn save(ok: bool) -> Result<str, str> { if ok { return Result.Ok("a" + "b"); } return Result.Err("c" + "d"); }
"#;

#[test]
fn maps_are_indexed_by_key() {
    backend_audit::check_all("map_index", &(PRELUDE.to_string() + r#"
fn main() {
    let m = mk();
    m["one"] += 10;
    m["two"] *= m["one"];
    m["x" + "y"] = 5;
    println(m["one"], m["two"], m["xy"], m.len);
    m[key("a")] = say(1);
    m[key("a")] += say(2);
    println(m["a!"]);
    let names = new_map<int, str>();
    names[1] = "a";
    names[1] += "b" + "c";
    names[2] = names[1];
    names[1] = "z";
    println(names[1], names[2]);
    let nodes = new_map<str, *N>();
    nodes["a"] = node("x");
    nodes["a"] = node("y");
    nodes["a"].s += "z";
    println(nodes["a"].s, nodes.len);
}
"#), "11 22 5 3\na 1 a 2 3\nz abc\nyz 1\n");
}

#[test]
fn loops_take_an_index_or_a_key() {
    backend_audit::check_all("pair_loops", &(PRELUDE.to_string() + r#"
fn main() {
    let m = mk();
    m["three"] = 3;
    for k, v in m {
        if v == 2 { continue; }
        print(k, v, "");
    }
    for k in m { print(k, ""); }
    for k, v in mk() { print(k, v, ""); }
    println();
    let b = new Bag { m: mk(), names: new_map() };
    for k, v in b.m { b.names[v] = k; }
    for i, s in b.names { print(i, s, ""); }
    for k in m { if k != "one" { m.remove(k); } }
    println(m.len);
    let v = new_vec<str>();
    v.push("a" + "b");
    v.push("c");
    for i, s in v { print(i, s, ""); }
    for i, c in "ab" { print(i, c, ""); }
    let a = [1, 2, 3];
    for i, x in a { a[i] = x * i; i = 100; }
    println(a);
    let sum = 0;
    for i in 1..=10 { sum += i; }
    for i in 3..=2 { sum = -1; }
    sum %= 50;
    println(sum, C.Red as u8, C.Green as u8);
    let _ = save(true);
    let _ = save(false);
}
"#), "one 1 three 3 one two three one 1 two 2 \n1 one 2 two 1\n0 ab 1 c 0 97 1 98 [0, 2, 6]\n5 0 44\n");
}

#[test]
fn index_loops_prove_their_bounds() {
    let dir = TestDir(temp_test_dir("index_loop_proof"));
    fs::write(dir.0.join("main.qed"), "fn double(a: int[]) { for i, x in a { a[i] = x * 2; } }\nfn main() { double([1, 2]); }\n").unwrap();
    let report = qed::verify_file(&dir.0.join("main.qed"), VerifyMode::Strict, true).unwrap();
    assert_eq!(report.runtime_count(), 0);
}

#[test]
fn silent_mistakes_are_errors() {
    for (body, code, text) in [
        ("save(true);", "E0325", "may hold an error"),
        ("let m = mk(); m[1] = 2;", "E0301", "the keys of this map are 'str', found 'int'"),
        ("for i, j in 0..3 { }", "E0214", "only one loop variable"),
        ("let a = 1.5; a %= 2;", "E0301", "integer operands"),
        ("let a = 1; a %= 0;", "E0404", "division by zero"),
        ("let m = new_map<int, str>(); m[1] = \"a\"; let s = m[1]; m[1] = \"b\"; println(s);", "E0406", "'s'"),
        ("let m = mk(); for k, v in m { free(m); println(k); }", "E0406", "'k'"),
    ] {
        let dir = TestDir(temp_test_dir("silent_mistakes"));
        fs::write(dir.0.join("main.qed"), format!("{PRELUDE}fn main() {{ {body} }}")).unwrap();
        let err = qed::verify_file(&dir.0.join("main.qed"), VerifyMode::Hybrid, true).expect_err(body);
        assert_eq!(err.code, code, "{body}: {err}");
        assert!(err.message.contains(text), "{body}: {err}");
    }
}

/// `x & 7 == 3` was `x & (7 == 3)`, which no types allow.
#[test]
fn bitwise_operators_bind_stronger_than_comparisons() {
    check_all("precedence", r#"
fn main() {
    let x = 11;
    println(x & 7 == 3, x | 4 != 15, 8 < x ^ 1, x & 1 == 1 && x & 4 == 0);
    match x { 8 | 11 => println("yes"), _ => println("no") }
}
"#, "true false true true\nyes\n");
}

#[test]
fn small_conveniences() {
    check_all("conveniences", r#"
struct Queue { items: int[]; }
impl Queue {
    fn new(items: int[] = [1, 2]) -> *Queue { return new Queue { items: items }; }
}
fn count(a: int[] = [7], t: str[] = []) -> int { a[0] += 1; return a[0] + t.len; }
fn main() {
    println(Queue.new(), Queue.new([]));
    println(count(), count(), count([1], ["x"]));
    println(f"{3.14159:.2f} {2.0:6.1f}|");
}
"#, "Queue { items: [1, 2] } Queue { items: [] }\n8 8 3\n3.14    2.0|\n");
    let dir = TestDir(temp_test_dir("impl_parameters"));
    let path = dir.0.join("main.qed");
    fs::write(&path, "struct Box<V> { v: V; }\nimpl Box<V> { fn get(self) -> V { return self.v; } }\nfn main() { }\n").unwrap();
    let err = qed::verify_file(&path, VerifyMode::Hybrid, true).unwrap_err();
    assert!(err.message.contains("unknown type 'V'") && err.to_string().contains("impl<V> Box<V>"), "{err}");
}
