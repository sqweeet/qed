//! `==` between structs, enums with payloads and slices.
use super::*;
use backend_audit::check_all;

#[test]
fn values_are_equal_by_content() {
    check_all("equality", r#"
enum Color { Red, Rgb(int) }
enum Tag { Named(str), Number(int) }
struct Pen { width: int; color: Color; }
struct Name { text: str; }
struct Node { v: int; }
impl Name { fn equals(self, other: Name) -> bool { return self.text.lower() == other.text.lower(); } }
fn find(n: int) -> Result<int, str> { return if n > 0 { Ok(n) } else { Err("neg" + "ative") }; }
fn loud() -> int[] { print("loud "); return [1]; }
fn same<T>(a: T, b: T) -> bool { return a == b; }
fn main() {
    let word = Some("x" + "y");
    println(word == Some("xy"), word == Some("x"), word == None, word != None);
    println(find(1) == Ok(1), find(-1) == Err("negative"), find(1) == find(2));
    let pen = Pen { width: 1, color: Color.Rgb(7) };
    println(pen == Pen { width: 1, color: Color.Rgb(7) }, pen == Pen { width: 1, color: Color.Red });
    println(Tag.Named("a") == Tag.Named("a"), Tag.Named("a") == Tag.Number(1));
    println(Name { text: "Bob" } == Name { text: "BOB" }, [Name { text: "a" }] != [Name { text: "A" }]);
    let list = [1, 2, 3];
    println(list == [1, 2, 3], list == [1, 2], list != [1, 2, 4], list[..1] == [1], list == []);
    println([["a"], ["b", "c"]] == [["a"], ["b", "c"]], [1.5] == [2.5]);
    println(loud() == loud());
    println(same(Some(1), None), same([1], [1]), same("a", "a"));
    let a = new Node { v: 1 }; let b = new Node { v: 1 };
    println(a == b, a == a);
}
"#, "true false false true\ntrue true false\ntrue false\ntrue false\ntrue false\ntrue false true true false\ntrue false\nloud loud true\nfalse true true\nfalse true\n");
}

#[test]
fn contracts_can_compare_values() {
    check_all("equality_contracts", r#"
fn first(a: int[]) -> int requires a != [] { return if a.len > 0 { a[0] } else { 0 }; }
fn port(p: Option<int>) -> int requires p != None { return p.get_or(0); }
fn main() { println(first([5]), port(Some(80))); }
"#, "5 80\n");
}

#[test]
fn values_of_different_types_are_not_compared() {
    for (body, message) in [
        ("println(Some(3) == Some(\"x\"));", "expects payload 'int', found 'str'"),
        ("println([1] == [\"x\"]);", "expects 'int', found 'str'"),
        ("let a = [1]; let b = [1.5]; println(a == b);", "cannot compare 'int[]' and 'float[]'"),
    ] {
        let dir = TestDir(temp_test_dir("equality_types"));
        let path = dir.0.join("main.qed");
        fs::write(&path, format!("fn main() {{ {body} }}\n")).unwrap();
        let error = qed::verify_file(&path, VerifyMode::Hybrid, true).map(|_| ()).unwrap_err().to_string();
        assert!(error.contains(message), "{body}\n{error}");
    }
}

/// The other side of the comparison says what `None` is.
#[test]
fn a_value_without_a_type_may_stand_on_the_left() {
    check_all("equality_left", r#"
fn load(i: int) -> Result<int, str> { print(i, ""); if i > 1 { return Ok(i); } return Err(f"bad {i}"); }
fn main() {
    let o: Option<int> = None; let list = [1];
    println(None == o, Some(1) == o, None != o, o == None, [] == list, Some(3) == Some(3));
    println(Err("bad 0") == load(0), Ok(5) == load(5), Ok(1) != load(1));
}"#, "true false false true false true\n0 5 1 true true true\n");
}
