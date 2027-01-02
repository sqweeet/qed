//! Trees whose nodes lead to each other through several types: freeing a deep
//! one must not use the stack for every level.
use super::*;
use backend_audit::check_all;

const DEEP: &str = r#"
struct Expr { line: int; own kind: Kind; }
enum Kind { Num(int), Text(str), Add(*Pair), List(*Vec<*Expr>), Not(*Expr) }
struct Pair { own left: *Expr; own right: *Expr; }
struct Row { own name: str; kids: Row[]; }
struct Json { own map: *Map<str, *Json>; n: int; }
enum Chain { End, More(*Link) }
struct Link { own next: Chain; own side: *Json; }
fn num(n: int) -> *Expr { return new Expr { line: 1, kind: Kind.Num(n) }; }
fn main() {
  let e = num(0); let r = num(1);
  for i in 0..400000 {
    e = new Expr { line: i, kind: Kind.Add(new Pair { left: e, right: new Expr { line: 2, kind: Kind.Text(f"t{i}") } }) };
    let v: *Vec<*Expr> = new_vec(); v.push(num(i)); v.push(r); v.push(num(3));
    r = new Expr { line: i, kind: if i % 2 == 0 { Kind.List(v) } else { Kind.Not(new Expr { line: 0, kind: Kind.List(v) }) } };
  }
  let row = Row { name: "x", kids: [] };
  for i in 0..200000 { let k = make Row[2]; k[1] = move row; row = Row { name: f"r{i}", kids: k }; }
  let j = new Json { map: new_map(), n: 0 };
  let c = Chain.End;
  for i in 0..200000 { let m: *Map<str, *Json> = new_map(); m.insert("a", j); m.insert("b", new Json { map: new_map(), n: i }); j = new Json { map: m, n: i };
    c = Chain.More(new Link { next: c, side: null }); }
  match c { Chain.More(l) => { l.side = j; } _ => {} }
  println(e.line, r.line, row.name);
}
"#;

#[test]
fn deep_trees_of_several_types_are_freed() {
    check_all("deep_drops", DEEP, "399999 399999 r199999\n");
}

const COUNTED: &str = r#"
struct Expr { own kind: Kind; }
enum Kind { Num(int), Text(str), Add(*Pair), List(*Vec<*Expr>), Not(*Expr) }
struct Pair { own left: *Expr; own right: *Expr; }
struct Row { own name: str; kids: Row[]; }
fn text(n: int) -> *Expr { return new Expr { kind: Kind.Text(f"t{n}") }; }
fn main() {
    let e = text(0);
    for i in 0..1000 {
        let v: *Vec<*Expr> = new_vec();
        v.push(text(i));
        v.push(move e);
        v.push(new Expr { kind: Kind.Not(text(i)) });
        e = new Expr { kind: Kind.Add(new Pair { left: new Expr { kind: Kind.List(v) }, right: text(i) }) };
    }
    let row = Row { name: "x", kids: [] };
    for i in 0..1000 { let k = make Row[2]; k[1] = move row; row = Row { name: f"r{i}", kids: k }; }
    let copy = e.clone();
    match copy.kind { Kind.Add(p) => { p.left = null; } _ => {} }
    println(row.name, row.kids.len);
}
"#;

#[test]
fn every_part_of_a_deep_tree_is_freed() {
    let dir = TestDir(temp_test_dir("deep_drops_leaks"));
    let entry = dir.0.join("main.qed");
    fs::write(&entry, COUNTED).unwrap();
    let bin = bin_path(&dir.0, "app");
    qed::compile_to_binary(&entry, &bin, &BuildOptions::default()).unwrap();
    leaks::assert_no_leaks("deep_drops", &bin);
}
