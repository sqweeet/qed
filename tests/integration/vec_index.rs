//! `v[i]` on a `Vec`: which element it reaches, and what it may not outlive.

use super::*;

const PRELUDE: &str = r#"
import std.vec { Vec, new_vec };
struct P { x: int; y: int; }
impl P {
    fn sum(self) -> int { return self.x + self.y; }
    fn inc(self, by: int) -> int { self.x += by; return self.x; }
    fn me(self) -> *P { return self; }
    fn grow(self, v: *Vec<P>) { more(v); self.x = 7; }
}
struct Q { p: P; z: int; }
struct Bag { own items: *Vec<P>; }
struct N { own s: str; }
fn one() -> *Vec<P> { let v = new_vec<P>(); v.push(P { x: 1, y: 2 }); return v; }
fn more(v: *Vec<P>) -> int { for i in 0..100 { v.push(P { x: 1, y: 1 }); } return 5; }
fn empty(b: *Bag) -> int { b.items = new_vec(); return 6; }
fn point() -> P { return P { x: 1, y: 2 }; }
fn node(s: str) -> *N { return new N { s: s + "" }; }
fn say(n: int) -> int { print(n, ""); return n; }
"#;

#[test]
fn elements_are_read_and_written_in_place() {
    crate::backend_audit::check_all("vec_index", &(PRELUDE.to_string() + r#"
fn main() {
    let v: *Vec<int> = new_vec();
    for i in 0..5 { v.push(i * i); }
    v[1] = 100;
    v[2] += 7;
    v[say(3)] *= say(2);
    println(v[0], v[1], v[2], v[3], v[4]);
    let names: *Vec<str> = new_vec();
    names.push("a");
    names.push("b" + "c");
    names[0] += "!";
    names[1] = f"{names[0]}{names[1]}";
    names[0] = names[1];
    println(names[0], names[1]);
    let ps = one();
    ps[0].x = more(ps);
    ps[0].y += ps[0].x;
    ps[0].inc(3);
    ps[0].me().y -= 1;
    let copy = ps[0];
    copy.x = 0;
    println(ps[0].x, ps[0].y, ps[0].sum(), ps.len);
    let qs: *Vec<Q> = new_vec();
    qs.push(Q { p: point(), z: 3 });
    qs[0].p.x = 9;
    qs[0].p.inc(1);
    println(qs[0].p.x, qs[0].z);
    let bag = new Bag { items: one() };
    bag.items[0].x = 8;
    println(bag.items[0].inc(1), bag.items[0].x);
    let nodes: *Vec<*N> = new_vec();
    nodes.push(node("a"));
    nodes[0] = node("b");
    nodes[0].s += "c";
    println(nodes[0].s);
    let grid: *Vec<*Vec<int>> = new_vec();
    for i in 0..3 { grid.push(new_vec()); for j in 0..3 { grid[i].push(i * j); } }
    grid[2][1] = 50;
    println(grid[2][1], grid[1][2]);
}
"#), "3 2 0 100 11 18 16\na!bc a!bc\n8 6 14 101\n10 3\n9 9\nbc\n50 2\n");
}

#[test]
fn elements_do_not_outlive_their_buffer() {
    for (name, body, code) in [
        ("receiver and vector", "let v = one(); v[0].grow(v);", "E0406"),
        ("argument grows the vector", "let v = one(); v[0].inc(more(v));", "E0406"),
        ("method returns self", "let v = one(); let p = v[0].me(); more(v); println(p.x);", "E0406"),
        ("replaced element", "let v: *Vec<*N> = new_vec(); v.push(node(\"a\")); let n = v[0]; v[0] = node(\"b\"); println(n.s);", "E0406"),
        ("moved value", "let v: *Vec<*N> = new_vec(); v.push(node(\"a\")); let n = node(\"b\"); v[0] = n; println(n.s);", "E0406"),
        ("out of range", "let v = one(); v[1].x = 3;", "E0402"),
        ("copy of a call", "point().x = 5;", "E0301"),
        ("copy of an element", "let v = one(); v.last().x = 5;", "E0301"),
        ("vector of a call", "one()[0].x = 5;", "E0301"),
    ] {
        let dir = TestDir(temp_test_dir("vec_index_errors"));
        fs::write(dir.0.join("main.qed"), format!("{PRELUDE}fn main() {{ {body} }}")).unwrap();
        let err = qed::verify_file(&dir.0.join("main.qed"), VerifyMode::Hybrid, true).expect_err(name);
        assert_eq!(err.code, code, "{name}: {err}");
        assert!(!err.to_string().contains("__"), "{name}: {err}");
    }
}

#[test]
fn a_replaced_vector_is_checked_again() {
    let dir = TestDir(temp_test_dir("vec_index_swap"));
    let source = format!("{PRELUDE}fn main() {{ let b = new Bag {{ items: one() }}; b.items[0].x = empty(b); }}");
    fs::write(dir.0.join("main.qed"), source).unwrap();
    let run = Command::new(env!("CARGO_BIN_EXE_qedc")).arg("run").arg(dir.0.join("main.qed")).output().unwrap();
    assert_eq!(run.status.code(), Some(1));
    let text = String::from_utf8_lossy(&run.stderr);
    assert!(text.contains("of 'vec.Vec<P>.check_index' failed"), "{text}");
}
