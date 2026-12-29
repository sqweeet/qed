//! Generic calls without type arguments, and what the errors say about types.

use super::*;

const PRELUDE: &str = r#"
import std.vec { Vec, new_vec };
import std.option { Option };
struct Pair<A, B> { a: A; b: B; }
fn pick<T>(c: bool, a: T, b: T) -> T { return if c { a } else { b }; }
fn none<T>() -> int { return 1; }
"#;

fn error(name: &str, body: &str) -> qed::diagnostics::CompileError {
    let dir = TestDir(temp_test_dir("inference_errors"));
    fs::write(dir.0.join("main.qed"), format!("{PRELUDE}{body}")).unwrap();
    qed::verify_file(&dir.0.join("main.qed"), VerifyMode::Hybrid, true).expect_err(name)
}

#[test]
fn calls_find_their_type_arguments() {
    backend_audit::check_all("inference", &(PRELUDE.to_string() + r#"
import std.map { Map, new_map };
import std.map as map;
import std.sort as sort;
import std.sort { min, max };
struct P { x: int; }
fn twice<T>(x: T) -> T { return pick(true, x, x); }
fn swap<A, B>(p: *Pair<A, B>) -> *Pair<B, A> { return new Pair { a: p.b, b: p.a }; }
fn apply<T, R>(x: T, f: fn(T) -> R) -> R { return f(x); }
fn first<T>(v: *Vec<T>) -> T { return v.get(0); }
fn half(n: int) -> float { return n as float / 2; }
fn count<T>(items: T[]) -> int { return items.len; }
fn some<T>(x: T) -> Option<T> { return Option.Some(x); }
fn less(a: *P, b: *P) -> int { return a.x - b.x; }
fn main() {
    println(pick(true, 1, 2), pick(false, "a", "b"), twice(2.5), twice(twice("z")));
    let b: u8 = 7;
    println(pick(false, 1, b), pick(true, b, 255));
    let v: *Vec<int> = new_vec();
    v.push(3);
    v.push(1);
    v.push(2);
    sort.sort_vec(v);
    println(first(v), v.get(2), max([4, 9, 2]), min([4.5, 2.5]), count(["x", "y"]));
    let q = swap(new Pair { a: 1, b: "one" });
    println(q.a, q.b, apply(5, half));
    let m: *Map<str, int> = new_map();
    map.add(m, "k", 2);
    map.add(m, "k", 3);
    println(m.get_or("k", 0), map.keys(m).len);
    match some(41) { Option.Some(x) => { println(x + 1); } Option.None => { } }
    let ps = [new P { x: 3 }, new P { x: 1 }];
    sort.sort_by(ps, less);
    println(ps[0].x, f"{pick(true, 5, 6)}");
}
"#), "1 b 2.5 z\n7 7\n1 3 9 2.5 2\none 1 2.5\n5 1\n42\n1 5\n");
}

#[test]
fn open_and_contradictory_calls_are_rejected() {
    for (name, body, code, text) in [
        ("open", "fn main() { none(); }", "E0322", "cannot tell the type 'T' of 'none<T>'"),
        ("open struct", "fn main() { let v = new_vec(); }", "E0322", "cannot tell the type 'T'"),
        ("conflict", "fn main() { let s = \"a\"; pick(true, s, 1.5); }", "E0322", "both 'str' and 'float'"),
        ("count", "fn main() { pick(true, 1); }", "E0318", "expects 3 argument(s), got 2"),
        ("context", "fn main() { let k: int = pick(true, 2.5, 1.5); }", "E0301", "expected 'int', found 'float'"),
    ] {
        let err = error(name, body);
        assert_eq!(err.code, code, "{name}: {err}");
        assert!(err.message.contains(text), "{name}: {err}");
    }
}

#[test]
fn errors_name_types_as_the_program_does() {
    let err = error("names", r#"
fn a(v: *Vec<str>) -> int { return v; }
fn b() -> Option<int> { return 1; }
fn c() { let v = new_vec<Option<int>>(); v.push(2); }
fn d(p: *Pair<str, *Vec<int>>) -> int { return p; }
fn main() { pick(true, "a", 1); }
"#);
    let text = err.to_string();
    for part in [
        "expected 'int', found '*Vec<str>'",
        "expected 'Option<int>', found 'int'",
        "'Vec<Option<int>>.push' expects 'Option<int>'",
        "found '*Pair<str, *Vec<int>>'",
        "argument 3 of 'pick<str>' expects 'str', found 'int'",
    ] {
        assert!(text.contains(part), "{part}: {text}");
    }
    assert!(!text.contains("__"), "{text}");
}

#[test]
fn every_function_reports_its_first_error() {
    let err = error("several", r#"
fn a() -> int { return "x"; }
fn b() { let x = nope(1); let y = also_nope(); }
fn main() { }
test "t" { zzz(); }
"#);
    let codes: Vec<_> = std::iter::once(&err).chain(&err.more).map(|e| e.code).collect();
    assert_eq!(codes, ["E0301", "E0317", "E0317"], "{err}");
    assert_eq!(err.to_json().matches("\"code\"").count(), 3);
    // The second one in `b` may only follow from the first.
    assert!(err.more.iter().all(|e| !e.message.contains("also_nope")), "{err}");
}

/// The compiler used to make two types of `Option<Item>`, one for the written
/// type and one for the inferred one.
#[test]
fn an_inferred_enum_argument_gives_the_written_type() {
    backend_audit::check_all(
        "inferred_enum",
        r#"
import std.option { Option };
import std.map { Map, new_map };
enum Item { Nil, Text(str) }
enum Kind { A, B }
fn show(o: Option<Item>, k: Option<Kind>) { println(o, k); }
fn main() {
    let list: Option<Item>[] = [Option.None];
    let x = Option.Some(Item.Text(f"a{1}"));
    list[0] = x;
    let deep = Option.Some(Option.Some(Item.Nil));
    let same: Option<Option<Item>> = deep;
    let map: *Map<Kind, int> = new_map();
    map.insert(Kind.B, 2);
    show(list[0], Option.Some(Kind.B));
    println(same, map);
}
"#,
        "Some(Text(\"a1\")) Some(B)\nSome(Some(Nil)) {B: 2}\n",
    );
}
