//! Slices own the enums in them: making, replacing, moving and copying them.
use super::*;
use backend_audit::check_all;

const HEAD: &str = r#"
import std.vec { Vec, new_vec };
import std.option { Option };
import std.result { Result };
struct Row { own name: str; n: int; }
struct Node { v: int; }
enum Item { Nil, Text(str), Num(int) }
enum Shape { Dot, List(int[]), Names(str[]), Line(Row), Deep(Shape[]) }
enum Link { None, To(*Node) }
enum Mixed { Nil, Text(str), Own(*Node) }
fn link(n: *Node) -> Link { return Link.To(n); }
fn shape(i: int) -> Shape {
    if i == 0 { return Shape.List([i, 2]); }
    if i == 1 { return Shape.Names([f"q{i}", "z"]); }
    if i == 2 { return Shape.Line(Row { name: f"r{i}", n: i }); }
    return Shape.Deep([shape(i - 1), Shape.Dot]);
}
"#;

const MAIN: &str = r#"
fn renew(items: Item[], i: int) { items[i] = Item.Text(f"new {i}"); }
fn first(items: Item[]) -> Item { return move items[0]; }
fn keep(items: Item[], item: Item) { items[0] = item; }
fn longer(own a: Item[], b: Item[]) -> Item[] { if a.len > b.len { return a; } return b[..]; }
fn next(i: int) -> Option<str> { if i == 2 { return Option.None; } return Option.Some(f"n{i}"); }
fn both(i: int) -> Option<Option<str>[]> {
    let early = [next(i)];
    let a = next(i)?;
    let out = make Option<str>[2];
    out[1] = Option.Some(a);
    let b = next(i + 1)?;
    out[0] = Option.Some(b);
    return Option.Some(out);
}
fn stop(i: int) -> int {
    for k in 0..4 {
        let items = [Item.Text(f"k{k}"), shape_name(k)];
        if k == 1 { continue; }
        if k == i { return items.len + k; }
        if k == 3 { break; }
    }
    return 0;
}
fn shape_name(i: int) -> Item { return Item.Text(f"shape {i}"); }
fn main() {
    let items = [Item.Text("a" + "b"), Item.Num(3), Item.Text("lit")];
    items[1] = Item.Text(f"x{items.len}");
    items[2] = items[0];
    items[0] = items[0];
    renew(items, 0);
    println(items);
    let kept = Item.Text(f"kept {1}");
    keep(items, kept);
    println(kept, items, first(items), items[0]);
    let swap = move items[1]; items[1] = move items[2]; items[2] = swap;
    println(items, items[1..], items.clone());
    println(longer([Item.Nil], items), longer([kept], [Item.Nil]));
    let same = [items[1], items[1]];
    items[1] = Item.Nil;
    println(same);
    for item in same { match item { Item.Text(t) => { println(t.len); } _ => {} } }

    let shapes = [shape(0), shape(1), shape(2), shape(3)];
    shapes[0] = shape(4);
    let old = move shapes[1];
    println(old, shapes, shapes[2..4], shapes[3].clone());
    let grid = [[shape(1)], [shape(2)]];
    grid[0][0] = shape(0);
    grid[1] = [shape(3)];
    println(grid);

    println(both(0), both(1), both(2));
    println(stop(0), stop(2), stop(9));
    let results: Result<str, Row>[] = [Result.Ok(f"ok {1}"), Result.Err(Row { name: f"bad {2}", n: 2 })];
    results[0] = Result.Ok(f"ok {3}");
    println(results);
    let list = new_vec<Item[]>();
    list.push([Item.Text(f"in {1}")]);
    list[0][0] = Item.Text(f"in {2}");
    let out = list.pop();
    println(list.len, out);
    let mixed = [Mixed.Own(new Node { v: 1 }), Mixed.Text(f"m{1}")];
    mixed[0] = Mixed.Text(f"m{2}");
    println(mixed);
    arena { let a = [Item.Text(f"arena {1}"), Item.Nil]; a[1] = Item.Text(f"arena {2}"); println(a); }

    let node = new Node { v: 5 };
    let links = [link(node), Link.None];
    links[1] = links[0];
    match links[1] { Link.To(n) => { println(n.v); } Link.None => {} }
    println(node.v);
}
"#;

const OUTPUT: &str = r#"[Text("new 0"), Text("x3"), Text("ab")]
Text("kept 1") [Text("kept 1"), Text("x3"), Text("ab")] Text("kept 1") Nil
[Nil, Text("ab"), Text("x3")] [Text("ab"), Text("x3")] [Nil, Text("ab"), Text("x3")]
[Nil, Text("ab"), Text("x3")] [Nil]
[Text("ab"), Text("ab")]
2
2
Names(["q1", "z"]) [Deep([Deep([Line(Row { name: "r2", n: 2 }), Dot]), Dot]), Dot, Line(Row { name: "r2", n: 2 }), Deep([Line(Row { name: "r2", n: 2 }), Dot])] [Line(Row { name: "r2", n: 2 }), Deep([Line(Row { name: "r2", n: 2 }), Dot])] Deep([Line(Row { name: "r2", n: 2 }), Dot])
[[List([0, 2])], [Deep([Line(Row { name: "r2", n: 2 }), Dot])]]
Some([Some("n1"), Some("n0")]) None None
2 4 0
[Ok("ok 3"), Err(Row { name: "bad 2", n: 2 })]
0 [Text("in 2")]
[Text("m2"), Text("m1")]
[Text("arena 1"), Text("arena 2")]
5
5
"#;

#[test]
fn slices_own_their_enums() {
    let source = format!("{HEAD}{MAIN}");
    check_all("enum_rows", &source, OUTPUT);
    let dir = TestDir(temp_test_dir("enum_rows_leaks"));
    fs::write(dir.0.join("main.qed"), source).unwrap();
    let bin = bin_path(&dir.0, "app");
    qed::compile_to_binary(&dir.0.join("main.qed"), &bin, &BuildOptions::default()).unwrap();
    leaks::assert_no_leaks("enum_rows", &bin);
}

#[test]
fn an_enum_in_a_slice_has_one_owner() {
    let dir = TestDir(temp_test_dir("enum_owner"));
    let path = dir.0.join("main.qed");
    for (body, message, hint) in [
        ("let a = [shape(1), shape(2)]; a[0] = a[1]; println(a);", "is borrowed from 'a'", ".clone()"),
        ("let a = [shape(1)]; let s = a[0]; a[0] = Shape.Dot; println(s);", "may replace this element of 'a'", ""),
        ("let a = [Item.Text(\"a\")]; let s = a[0]; a[0] = Item.Nil; println(s);", "may replace this element of 'a'", ""),
        ("let a = [shape(1)]; let s = a[0]; let t = move a[0]; println(s, t);", "moves a part out of 'a'", ""),
        ("let s = shape(1); let a = [s]; println(s, a);", "use of moved value 's'", ""),
        ("let n = new Node { v: 1 }; let a = [Link.To(n)]; let b = move a[0]; println(a.len);", "'move' takes a local variable", "remove `move`"),
    ] {
        fs::write(&path, format!("{HEAD}fn main() {{ {body} }}\n")).unwrap();
        let error = qed::compile_to_binary(&path, &bin_path(&dir.0, "app"), &BuildOptions::default()).unwrap_err().to_string();
        assert!(error.contains(message) && error.contains(hint), "{body}\n{error}");
    }
}
