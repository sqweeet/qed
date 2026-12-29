//! `value.clone()`: a copy with memory of its own, for every kind of type.

use super::backend_audit::check_all;
use super::memory_audit::{rejected, runs};

#[test]
fn a_clone_shares_nothing_that_is_owned() {
    runs("clone_all", CLONE, CLONED);
    check_all("clone_all_modes", CLONE, CLONED);
}

const CLONE: &str = r##"struct Row { own city: str; n: int; }
struct Deep { own rows: *Vec<Row>; own by: *Map<str, Row>; list: Row[]; words: str[]; grid: int[][]; own one: *Row; note: str; link: *Row; own opt: Option<Row>; }
struct Node { v: int; own s: str; own next: *Node; }
struct Tree { v: int; own l: *Tree; own r: *Tree; }
struct Own { own s: str; }
impl Own { fn clone(self) -> Own { return Own { s: self.s + "*" }; } }
struct Has { own o: Own; own p: *Own; }
enum Shape { Dot, Line(Row), Text(str), Many(*Vec<int>) }
fn mk(i: int) -> Row { return Row { city: f"city {i}", n: i }; }
fn twice<T>(x: T) -> *Vec<T> { let v: *Vec<T> = new_vec(); v.push(x.clone()); v.push(x.clone()); return v; }
fn main() {
    let a = mk(1); let b = a.clone(); b.city = "other"; b.n = 5; println(a, b);
    let s = "x" + "y"; let t = s.clone(); s = "new"; println(t, s, "lit".clone(), 5.clone());
    let link = new Row { city: "L", n: 0 };
    let d = new Deep { rows: new_vec(), by: new_map(), list: [mk(1), mk(2)], words: ["a" + "b", "c" + "d"], grid: make int[2][3], one: new Row { city: "one" + "1", n: 1 }, note: "note", link: link, opt: Some(mk(7)) };
    d.rows.push(mk(3)); d.by["k"] = mk(4); d.grid[1][2] = 9;
    let e = d.clone();
    d.rows[0].city = "ch"; d.by["k"].city = "ch"; d.list[0].city = "ch"; d.words[0] = "ch"; d.grid[1][2] = 0; d.one.city = "ch"; d.opt = None;
    println(e); println(e.link == link, d);
    let n: *Node = null; for i in 0..200000 { n = new Node { v: i, s: "n" + "o", next: move n }; }
    let m = n.clone(); n.next.s = "zz"; let c = 0; let at = m; while at != null { c += at.v; at = at.next; } println(c, m.next.s);
    let tr = new Tree { v: 1, l: new Tree { v: 2, l: null, r: null }, r: null }; let tc = tr.clone(); tr.l.v = 5; println(tc);
    let h = Has { o: Own { s: "o" }, p: new Own { s: "p" } }; let hc = h.clone(); println(hc.o.s, hc.p.s);
    let s1 = Shape.Text("t"); println(s1.clone(), Shape.Dot.clone()); let s2 = Shape.Many(new_vec()); println(s2.clone());
    let ln = Shape.Line(mk(3)); let lc = ln.clone(); println(lc);
    let v = twice(mk(8)); println(v, twice(4), twice("s" + "t"), twice([1, 2]));
    let set: *Set<str> = new_set(); set.insert("q"); let sc = set.clone(); set.insert("w"); println(sc, set);
    let nul: *Row = null; println(nul.clone() == null);
    let nv: *Vec<Row> = null; println(nv.clone() == null);
}
"##;
const CLONED: &str = r##"Row { city: "city 1", n: 1 } Row { city: "other", n: 5 }
xy new lit 5
Deep { rows: [Row { city: "city 3", n: 3 }], by: {"k": Row { city: "city 4", n: 4 }}, list: [Row { city: "city 1", n: 1 }, Row { city: "city 2", n: 2 }], words: ["ab", "cd"], grid: [[0, 0, 0], [0, 0, 9]], one: Row { city: "one1", n: 1 }, note: "note", link: *Row, opt: Some(Row { city: "city 7", n: 7 }) }
true Deep { rows: [Row { city: "ch", n: 3 }], by: {"k": Row { city: "ch", n: 4 }}, list: [Row { city: "ch", n: 1 }, Row { city: "city 2", n: 2 }], words: ["ch", "cd"], grid: [[0, 0, 0], [0, 0, 0]], one: Row { city: "ch", n: 1 }, note: "note", link: *Row, opt: None }
19999900000 no
Tree { v: 1, l: Tree { v: 2, l: null, r: null }, r: null }
o* p
Text("t") Dot
Many([])
Line(Row { city: "city 3", n: 3 })
[Row { city: "city 8", n: 8 }, Row { city: "city 8", n: 8 }] [4, 4] ["st", "st"] [[1, 2], [1, 2]]
{"q"} {"q", "w"}
true
true
"##;

const HEAD: &str = r#"
struct View { s: str; }
struct Cur { v: View; own t: str; }
struct Item { own s: str; tag: str; own next: *Item; }
struct Raw { own data: *int; }
struct Box { own r: *Raw; }
"#;

/// They used to share what the map owns, and it was freed twice.
#[test]
fn lists_of_values_are_copies() {
    let source = r#"import std.map { keys, values }; import std.vec { from_slice };
struct R { own s: str; }
fn main() {
    let m: *Map<int, Option<str>> = new_map(); m[1] = Some(f"t{1}"); let all = values(m); m.clear(); println(all);
    let r: *Map<R, R> = new_map(); r[R { s: "k" + "1" }] = R { s: "v" + "1" };
    let k = keys(r); let v = values(r); r.clear(); println(k, v, from_slice(["a" + "b"]), from_slice([R { s: "q" }]));
}"#;
    runs("clone_values", source, "[Some(\"t1\")]\n[R { s: \"k1\" }] [R { s: \"v1\" }] [\"ab\"] [R { s: \"q\" }]\n");
}

/// A clone still refers to what the original only refers to.
#[test]
fn a_clone_does_not_outlive_what_the_original_borrows() {
    for (name, body) in [
        ("clone_view", r#"let c = Cur { v: View { s: t }, t: "x" }; let d = c.clone(); println(t); t = "new"; println(t, d.v.s);"#),
        ("clone_list", r#"let n = new Item { s: "1", tag: "", next: new Item { s: "2", tag: t, next: null } }; let m = n.clone(); println(t); t = "new"; println(t, m.next.tag);"#),
        ("clone_vec", r#"let v: *Vec<Cur> = new_vec(); v.push(Cur { v: View { s: t }, t: "x" }); let w = v.clone(); println(t); free(v); t = "new"; println(t, w[0].v.s);"#),
        ("clone_map", r#"let m: *Map<int, Cur> = new_map(); m[1] = Cur { v: View { s: t }, t: "x" }; let k = m.clone(); println(t); t = "new"; println(t, k[1].v.s);"#),
    ] {
        rejected(name, &format!("{HEAD}fn main() {{ let t = \"a\" + \"b\"; {body} }}"), "E0406", &["points to freed memory", "'t'"]);
    }
}

#[test]
fn a_raw_buffer_cannot_be_cloned() {
    for (name, body, part) in [
        ("clone_raw", "let p = new int[3]; let c = p.clone();", "a '*int' cannot be cloned"),
        ("clone_raw_inside", "let b = Box { r: new Raw { data: new int[3] } }; let c = b.clone();", "its field 'data'"),
    ] {
        rejected(name, &format!("{HEAD}fn main() {{ {body} }}"), "E0317", &[part, "does not know how many elements"]);
    }
}
