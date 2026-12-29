//! Tuples: types, literals, taking them apart, members that own memory.

use super::backend_audit::check_all;
use super::memory_audit::{rejected, runs};

const HEAD: &str = r#"
struct Node { own name: str; v: int; }
fn node(i: int) -> *Node { return new Node { name: f"n{i}", v: i }; }
fn two(i: int) -> (*Node, *Node) { return (node(i), node(i + 1)); }
fn named(i: int) -> (int, str) { return (i, f"a{i}"); }
"#;

/// The same output from every backend, with and without `--safe`.
fn all(name: &str, body: &str, expected: &str) {
    let source = format!("{HEAD}{body}");
    runs(name, &source, expected);
    check_all(&format!("{name}_modes"), &source, expected);
}

#[test]
fn values_and_members() {
    all("tuple_values", r#"
fn show(a: (int, str), b: (float, float), c: int) -> str { return f"{a} {b.0} {c}"; }
fn eight() -> (int, int, int, int, int, int, int, int) { return (1, 2, 3, 4, 5, 6, 7, 8); }
fn main() {
    let t: (int, (str, (float, bool))) = (1, ("q", (2, true)));
    println(t.1.1.0, t.1.1.1, t);
    let x: (int) = (1); println(x, ((1, 2)), (1 + 2) * 3);
    println(show((1, "x"), (1.5, 2.5), 3), eight().7, named(4).1);
    let u = (1, "a"); u.0 += 5;
    println(u == (6, "a"), (1, "a") == u, u != (6, "b"), f"{u} {u.0:4}");
    let v = ((1, 2), 3); let w = v.0; w.0 = 9; println(v, w);
    let cells = make (int, bool)[2]; cells[1] = (4, true); println(cells);
    let (a, b): (u8, float) = (65, 2.5); println(a, b);
    let f = named; println(f(2).1, (f, 2).0(3).1);
}"#, "2 true (1, (\"q\", (2, true)))\n1 (1, 2) 9\n(1, \"x\") 1.5 3 8 a4\ntrue false true (6, \"a\")    6\n\
      ((1, 2), 3) (9, 2)\n[(0, false), (4, true)]\n65 2.5\na2 a3\n");
}

#[test]
fn taking_apart() {
    all("tuple_apart", r#"
fn say(x: int) -> int { println("say", x); return x; }
fn product(o: Option<(int, int)>) -> int { let Some((a, b)) = o else { return -1; }; return a * b; }
fn steps(d: int) -> (int, int) { if d <= 0 { return (0, 1); } let (a, b) = steps(d - 1); return (b, a + b); }
fn main() {
    let (a, (b, _)) = (say(1), (say(2), say(3)));
    (a, b) = (b, a + b); println(a, b);
    (_, a) = (0, 7); println(a, steps(20));
    let v = new_vec<(str, int)>();
    for i in 0..3 { v.push((f"w{i}", i)); }
    outer: for (s, k) in v { for j in 0..3 { if k == 1 { continue outer; } if j == k { break; } println(s, j); } }
    for i, (s, k) in v { println(i, s, k); }
    println(product(Some((3, 4))), product(None));
    if let Some((x, 5)) = Some((1, 5)) { println(x); } else { println("no"); }
    let (l, r) = (f"l{a}", f"r{a}"); (l, r) = (r + "1", l + "2"); println(l, r);
}"#, "say 1\nsay 2\nsay 3\n2 3\n7 (6765, 10946)\nw2 0\nw2 1\n0 w0 0\n1 w1 1\n2 w2 2\n12 -1\n1\nr71 l72\n");
}

#[test]
fn patterns() {
    all("tuple_patterns", r#"
const RED: int = 3;
enum Dir { L, R }
enum Tree { Leaf, Pair((int, str)), Deep((Option<str>, (int, str))) }
fn text(t: Tree) -> str {
    return match t {
        Tree.Deep((Some("a"), (1 | 2, _))) => "a12",
        Tree.Deep((Some(s), (n, u))) => f"{s} {n} {u}",
        Tree.Deep((None, (3..=5, u))) => f"range {u}",
        Tree.Deep((None, _)) => "none",
        Tree.Pair((0, _)) => "zero",
        Tree.Pair((n, s)) => f"{n}{s}",
        Tree.Leaf => "leaf"
    };
}
fn go(d: Dir, b: bool) -> int { return match (d, b) { (Dir.L, true) => 1, (Dir.L, false) => 2, (Dir.R, _) => 3 }; }
fn take(own t: Tree) -> str {
    match move t {
        Tree.Deep((Some(s), (_, u))) => { return s; }
        Tree.Pair((n, s)) => { if n > 5 { return "big"; } return s; }
        _ => { return "other"; }
    }
}
fn main() {
    println(text(Tree.Deep((Some("a"), (2, "x")))), text(Tree.Deep((Some("a"), (3, "x")))));
    println(text(Tree.Deep((None, (4, "y")))), text(Tree.Deep((None, (9, "y")))));
    println(text(Tree.Pair((0, "x"))), text(Tree.Pair((7, "x"))), text(Tree.Leaf));
    println(go(Dir.L, true), go(Dir.L, false), go(Dir.R, true));
    for i in 0..3 {
        println(take(if i == 0 { Tree.Leaf } else if i == 1 { Tree.Pair((i, f"p{i}")) } else { Tree.Deep((Some(f"d{i}"), (i, f"u{i}"))) }));
    }
    match (3, 4) { (RED, x) => println("red", x), _ => println("no") }
    let a = f"x{1}";
    println(match (a, 2) { ("x1", 2) => "hit", (_, n) => f"no{n}" }, a);
}"#, "a12 a 3 x\nrange y none\nzero 7x leaf\n1 2 3\nother\np1\nd2\nred 4\nhit x1\n");
}

#[test]
fn members_own_memory() {
    all("tuple_owners", r#"
struct Pair<T> { own t: (T, T); }
impl<T> Pair<T> { fn swap(self) { let (a, b) = move self.t; self.t = (b, a); } }
fn pick(c: bool) -> *Node { let (a, b) = two(1); if c { return a; } return b; }
fn early(i: int) -> Option<str> {
    let (n, s) = (node(i), f"k{i}");
    defer println("defer", s);
    if i == 1 { return None; }
    return Some(n.name.clone());
}
fn main() {
    println(pick(true).name, pick(false).name);
    for i in 0..3 { println(early(i)); }
    let (a, b) = two(1); (a, b) = (move b, move a); println(a.name, b.name);
    (a, b) = two(7); println(a.name, b.name);
    let t = two(1); (t.0, t.1) = (move t.1, move t.0); println(t.0.name, t.1.name);
    let c = t.clone(); c.0.v = 100; println(t.0.v, c.0.v, t == c);
    let (_, _) = two(1); two(3); println(two(4).1.name);
    let p = new Pair<str> { t: (f"a{1}", f"b{2}") }; p.swap(); println(p);
    let i = 0;
    while i < 3 { let (x, y) = two(i); i += 1; if i == 2 { continue; } let k = move x; println(k.name, y.name); }
    let o = Some((f"ab{1}", node(5)));
    match move o { Some(("zz", _)) => println("zz"), Some((s, m)) => { let q = move m; println(s, q.name); } None => {} }
}"#, "n1 n2\ndefer k0\nSome(\"n0\")\ndefer k1\nNone\ndefer k2\nSome(\"n2\")\nn2 n1\nn7 n8\nn2 n1\n2 100 false\nn5\n\
      Pair { t: (\"b2\", \"a1\") }\nn0 n1\nn2 n3\nab1 n5\n");
}

#[test]
fn generics_and_containers() {
    all("tuple_generic", r#"
fn turn<T, U>(x: T, f: fn(T) -> (T, U)) -> (U, T) { let (a, b) = f(x); return (b, a); }
fn first<T>(v: *Vec<(T, int)>) -> Option<(T, int)> { if v.len <= 0 { return None; } return Some(v[0].clone()); }
fn load(i: int) -> Result<(int, str), str> { if i > 2 { return Err("big"); } return Ok((i, f"e{i}")); }
fn size(i: int) -> Result<int, str> { let (a, s) = load(i)?; return Ok(a + s.len); }
fn main() {
    println(turn(5, fn(x: int) -> (int, str) => (x + 1, f"f{x}")), size(1), size(5));
    let v = new_vec<(str, int)>(); println(first(v)); v.push((f"z{1}", 1)); println(first(v));
    v.push(("y", 2)); v.sort_by(fn(a: (str, int), b: (str, int)) -> int => b.1 - a.1); println(v);
    let m = new_map<(int, str), (str, int)>();
    for i in 0..40 { m.insert((i % 20, f"k{i % 4}"), (f"v{i}", i)); }
    println(m.len, m.at((7, "k3")), m.contains((7, "k2")), m.remove((7, "k3")), m.len);
    let g = new_vec<(str, *Vec<int>)>(); g.push(("abc", new_vec<int>()));
    for (s, w) in g { w.push(s.len); } println(g);
}"#, "(\"f5\", 6) Ok(3) Err(\"big\")\nNone\nSome((\"z1\", 1))\n[(\"y\", 2), (\"z1\", 1)]\n20 (\"v27\", 27) false true 19\n[(\"abc\", [3])]\n");
}

#[test]
fn slices_own_their_tuples() {
    all("tuple_slices", r#"
struct Holder { own rows: (str, int)[]; }
fn rows(k: int) -> (str, *Node)[] { return [(f"k{k}", node(k)), (f"l{k}", node(k + 1))]; }
fn total(a: (str, int)[]) -> int { let t = 0; for (s, i) in a { t += s.len * i; } return t; }
fn main() {
    let a = rows(3); println(a[1].0, a[1].1.name); a = rows(4); a[0] = (f"new{1}", node(9)); println(a[0].1.name, a.len);
    println(total([(f"ab{1}", 2), (f"c{1}", 5)]));
    let o: Option<(str, int)>[] = [Some((f"a{1}", 1)), None]; o[1] = Some((f"b{2}", 2)); println(o);
    let h = new Holder { rows: [(f"x{1}", 1)] }; h.rows = [(f"y{1}", 2)]; println(h, h.clone().rows);
    for k in 0..3 { let b = [((f"x{k}", 1), node(k)), ((f"y{k}", 2), node(k))]; if k == 1 { continue; } println(b[1].0.0); if k == 2 { return; } }
}"#, "l3 n4\nn9 2\n16\n[Some((\"a1\", 1)), Some((\"b2\", 2))]\nHolder { rows: [(\"y1\", 2)] } [(\"y1\", 2)]\ny0\ny2\n");
}

#[test]
fn the_prover_knows_the_members() {
    all("tuple_prover", r#"
fn order(a: int, b: int) -> (int, int) ensures result.0 >= result.1 { if a > b { return (a, b); } return (b, a); }
fn ratio(own t: (int, int)) -> int requires t.1 > 0 { return t.0 / t.1; }
fn part(x: int, y: int) -> int { match (x, y) { (_, 0) => { return 0; } (a, b) => { return a / b; } } }
fn main() {
    let (hi, lo) = order(3, 9); prove(hi >= lo);
    let t = (1, 2); t.0 = 5; let (a, b) = t; t.1 = 7; prove(a == 5 && b == 2 && t.1 == 7);
    (a, b) = (b, a); prove(a == 2 && b == 5);
    println(hi - lo, ratio((6, 3)), part(8, 2), part(1, 0));
}"#, "6 2 4 0\n");
    for (name, body, code) in [
        ("tuple_false_claim", "let t = (1, 2); prove(t.1 == 3);", "E0400"),
        ("tuple_zero", "let (a, b) = (3, 0); println(a / b);", "E0404"),
        ("tuple_requires", "println(ratio((6, 0)));", "E0402"),
    ] {
        let ratio = "fn ratio(own t: (int, int)) -> int requires t.1 > 0 { return t.0 / t.1; }";
        rejected(name, &format!("{HEAD}{ratio} fn main() {{ {body} }}"), code, &[]);
    }
}

#[test]
fn wrong_uses_are_errors() {
    for (name, body, code, part) in [
        ("tuple_member", "println(named(1).5);", "E0313", "the tuple '(int, str)' has no member '5'"),
        ("tuple_count", "let (a, b, c) = named(1);", "E0313", "this pattern has 3 parts, but '(int, str)' has 2"),
        ("tuple_none", "let (a, b) = 5;", "E0313", "the pattern of a tuple cannot match 'int'"),
        ("tuple_partial", "let (a, 1) = (1, 2);", "E0210", "does not fit every value"),
        ("tuple_single", "let t = (1,);", "E0232", "at least two members"),
        ("tuple_nine", "let t = (1, 2, 3, 4, 5, 6, 7, 8, 9);", "E0232", "at most 8 members, found 9"),
        ("tuple_type", "let t: (int, int) = (1, \"a\");", "E0301", "member 1 of '(int, int)' expects 'int', found 'str'"),
        ("tuple_missing", "match (1, true) { (1, _) => {} (_, true) => {} }", "E0319", "nothing takes '(_, false)'"),
        ("tuple_unreachable", "match (1, 2) { (_, _) => {} (1, _) => {} }", "E0319", "unreachable"),
        ("tuple_null", "let t = (null, 1);", "E0322", "cannot tell the types of the members"),
        ("tuple_void", "let t = (nothing(), 1);", "E0301", "a member of a tuple cannot have type 'void'"),
        ("tuple_moved", "let t = two(1); let (a, b) = t; let u = move t; println(a.v);", "E0406", "its owner 't' was moved"),
        ("tuple_replaced", "let t = two(1); let k = t.0; t.0 = node(9); println(k.v);", "E0406", "may release this part of 't'"),
        ("tuple_swapped", "let t = two(1); (t.0, t.1) = (t.1, t.0);", "E0406", "'t.1' is borrowed from 't'"),
        ("tuple_twice", "let a = node(1); let t = (a, a);", "E0406", "released"),
        ("tuple_cleared", "let v = new_vec<(int, *Node)>(); v.push((1, node(1))); let (k, x) = v[0]; v.clear(); println(x.v);", "E0406", "may release this part of 'v'"),
    ] {
        rejected(name, &format!("{HEAD}fn nothing() {{}}\nfn main() {{ {body} }}"), code, &[part]);
    }
    rejected("tuple_extern", "extern fn f(t: (int, int)) -> int;\nfn main() { println(f((1, 2))); }", "E0301", &["a C function cannot take or return a tuple"]);
    rejected("tuple_leaves", &format!("{HEAD}fn g() -> str {{ let t = named(1); let (_, s) = t; return s; }}\nfn main() {{ println(g()); }}"), "E0406", &["borrowed from local 't'"]);
}
