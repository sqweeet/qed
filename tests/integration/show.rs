//! Text of structs, enums and containers.

use super::*;

const PRELUDE: &str = r#"
import std.vec { Vec, new_vec };
import std.map { Map, new_map };
import std.set { Set, new_set };
import std.option { Option };
import std.result { Result };
"#;

fn check(name: &str, source: &str, expected: &str) {
    backend_audit::check_all(name, &format!("{PRELUDE}{source}"), expected);
}

#[test]
fn structs_and_enums_print_their_parts() {
    check("show_values", r#"
enum Color { Red, Green = 5 }
struct Empty { }
struct P { x: int; y: float; name: str; }
struct Duo<A, B> { a: A; b: B; }
struct O { p: P; on: bool; c: u8; xs: float[]; ys: str[]; own duo: *Duo<int, Color>; }
fn say<T>(x: T) { println("got", x); }
fn parse(n: int) -> Result<int, str> { if n < 0 { return Result.Err("neg" + "!"); } return Result.Ok(n); }
fn main() {
    let c = Color.Green;
    println(c, [c, Color.Red], f"{c:<6}|{c:>6}|{c as int}");
    let p = P { x: 1, y: 2.5, name: "a\"b" };
    println(p, f"<{p}>", new Empty { });
    let o = new O { p: p, on: true, c: 7, xs: [1.5], ys: ["q"], duo: new Duo<int, Color> { a: 1, b: c } };
    println(o);
    println([o.p]);
    let gone: *P = null;
    println(gone);
    say(Duo<int, str> { a: 1, b: "z" });
    say(5);
    let none: Option<int> = Option.None;
    println(none, Option.Some("s"), [none, Option.Some(3)], parse(1), parse(-1));
}
"#, r#"Green [Green, Red] Green | Green|5
P { x: 1, y: 2.5, name: "a\"b" } <P { x: 1, y: 2.5, name: "a\"b" }> Empty {}
O { p: P { x: 1, y: 2.5, name: "a\"b" }, on: true, c: 7, xs: [1.5], ys: ["q"], duo: Duo { a: 1, b: Green } }
[P { x: 1, y: 2.5, name: "a\"b" }]
null
got Duo { a: 1, b: "z" }
got 5
None Some("s") [None, Some(3)] Ok(1) Err("neg!")
"#);
}

#[test]
fn containers_print_their_elements() {
    check("show_containers", r#"
struct N { v: int; }
fn main() {
    let v = new_vec<int>();
    println(v);
    v.push(1); v.push(2);
    println(v, f"{v:,}");
    let names = new_vec<str>();
    names.push("a"); names.push("b" + "c");
    println(names, f"{names:,}", f"{[1.5, 2.0]:,}");
    let nodes = new_vec<*N>();
    nodes.push(new N { v: 1 }); nodes.push(new N { v: 2 });
    println(nodes);
    let ages = new_map<str, int>();
    println(ages);
    ages["ann"] = 1; ages["bob"] = 2;
    println(ages);
    let groups = new_map<int, *Vec<str>>();
    groups.insert(7, names);
    println(groups);
    let s = new_set<str>();
    s.insert("a"); s.insert("b"); s.remove("a");
    println(s);
}
"#, r#"[]
[1, 2] 1, 2
["a", "bc"] a, bc 1.5, 2
[N { v: 1 }, N { v: 2 }]
{}
{"ann": 1, "bob": 2}
{7: ["a", "bc"]}
{"b"}
"#);
}

/// Pointers without `own` may lead back, and a list may be long.
#[test]
fn chains_and_cycles_end() {
    check("show_chains", r#"
enum Ex { Num(float), Add(*Two) }
struct Two { own a: Ex; own b: Ex; }
struct L { v: int; own next: *L; prev: *L; }
struct G { id: int; peers: (*G)[]; }
fn main() {
    println(Ex.Add(new Two { a: Ex.Num(1.5), b: Ex.Num(2.0) }));
    let a = new L { v: 1, next: null, prev: null };
    let b = new L { v: 2, next: null, prev: a };
    a.next = b;
    println(a);
    let g = new G { id: 1, peers: make *G[1] };
    g.peers[0] = g;
    println(g);
    let head: *L = null;
    for i in 0..100000 { head = new L { v: i, next: head, prev: null }; }
    let text = f"{head}";
    println(text.len < 5000, text.contains("..."));
}
"#, r#"Add(Two { a: Num(1.5), b: Num(2) })
L { v: 1, next: L { v: 2, next: null, prev: *L }, prev: null }
G { id: 1, peers: *G[1] }
true true
"#);
}

#[test]
fn to_str_of_the_type_comes_first() {
    check("show_custom", r#"
struct Money { cents: int; }
impl Money { fn to_str(self) -> str { return f"${self.cents / 100}.{self.cents % 100:02}"; } }
struct Bill { own total: *Money; n: int; }
enum Level { Low, High }
impl Level { fn to_str(self) -> str { return if self == Level.Low { "low" } else { "high" }; } }
fn main() {
    let m = new Money { cents: 1205 };
    println(m, [m], Money { cents: 7 });
    println(new Bill { total: new Money { cents: 5 }, n: 2 });
    println(Level.High, [Level.Low]);
}
"#, "$12.05 [$12.05] $0.07\nBill { total: $0.05, n: 2 }\nhigh [low]\n");
}

#[test]
fn layouts_write_digits_and_quotes() {
    check("show_layouts", r#"
fn main() {
    let b = 10 as u8;
    let s = "a\n";
    println(f"{255:x} {255:X} {255:08x} {5:b} {255:>6x}| {-1:x} {b:02x} {s:?} {s:>6?}| {7:?}");
}
"#, "ff FF 000000ff 101     ff| ffffffffffffffff 0a \"a\\n\"  \"a\\n\"| 7\n");
}

#[test]
fn printing_is_proven_and_checks_memory() {
    let dir = TestDir(temp_test_dir("show_strict"));
    let path = dir.0.join("main.qed");
    let source = "struct N { v: int; }\nenum C { A, B }\nfn main() { let v = new_vec<*N>(); v.push(new N { v: 1 }); println(v, [C.A], [[1]]); }";
    fs::write(&path, format!("{PRELUDE}{source}")).unwrap();
    let report = qed::verify_file(&path, VerifyMode::Strict, true).unwrap();
    assert_eq!(report.runtime_count(), 0);
    assert!(report.obligations.iter().all(|o| !o.function.contains("print")), "{:?}", report.obligations);
    fs::write(&path, "struct N { v: int; }\nfn main() { let n = new N { v: 1 }; free(n); println(n); }").unwrap();
    assert_eq!(qed::verify_file(&path, VerifyMode::Hybrid, true).unwrap_err().code, "E0406");
}
