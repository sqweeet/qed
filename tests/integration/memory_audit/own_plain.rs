//! `own v: T` where `T` owns nothing. The field is no owner then, so what it
//! borrows has to stay known.

use super::{rejected, runs, runs_everywhere};

const HEAD: &str = r#"
struct D { own s: str; }
struct V { p: *D; }
struct Text { t: str; n: int; }
enum G { Z, A(V) }
enum Color { Red, Green }
struct Box<T> { own v: T; }
impl<T> Box<T> {
    fn take(self) -> T { return move self.v; }
    fn put(self, own x: T) { self.v = x; }
}
struct Two { own v: V; own k: *D; }
fn d(n: int) -> *D { return new D { s: f"text {n}" }; }
fn eat(own x: *D) { }
"#;

#[test]
fn a_borrow_in_an_own_field_ends_with_its_owner() {
    for (name, body) in [
        ("struct", "let b = new Box<V> { v: V { p: o } }; eat(move o); println(b.v.p.s);"),
        ("text", "let b = new Box<Text> { v: Text { t: o.s, n: 1 } }; eat(move o); println(b.v.t);"),
        ("text_changed", "let b = new Box<Text> { v: Text { t: o.s, n: 1 } }; o.s = \"new\"; println(b.v.t);"),
        ("inner_store", "let b = new Box<Text> { v: Text { t: \"\", n: 1 } }; b.v.t = o.s; eat(move o); println(b.v.t);"),
        ("by_value", "let b = Two { v: V { p: o }, k: d(2) }; eat(move o); println(b.v.p.s);"),
        ("put", "let b = new Box<V> { v: V { p: null } }; b.put(V { p: o }); eat(move o); println(b.v.p.s);"),
        ("take", "let b = new Box<V> { v: V { p: o } }; let x = b.take(); eat(move o); println(x.p.s);"),
        ("moved", "let b = new Box<V> { v: V { p: o } }; let x = move b.v; eat(move o); println(x.p.s);"),
        ("ptr", "let p = o as ptr; let b = new Box<ptr> { v: p }; eat(move o); let q = b.v as *D; println(q.s);"),
        ("clone", "let b = new Box<V> { v: V { p: o } }; let c = b.clone(); eat(move o); println(c.v.p.s);"),
        (
            "enum_take",
            "let b = new Box<G> { v: G.A(V { p: o }) }; let x = b.take(); eat(move o);
             match x { G.A(t) => println(t.p.s), G.Z => println(\"z\") }",
        ),
    ] {
        let source = format!("{HEAD}fn main() {{ let o = d(1); {body} }}");
        rejected(&format!("own_plain_{name}"), &source, "E0406", &["points to freed memory"]);
    }
}

#[test]
fn a_moved_field_is_empty_whatever_it_holds() {
    let main = r#"
fn main() {
    let o = new Box<*D> { v: d(1) };
    let b = new Box<V> { v: V { p: o.v } };
    let x = b.take();
    println(x.p.s, b.v.p == null);
    let k = new Box<*D> { v: d(2) };
    b.put(V { p: k.v });
    println(b.v.p.s);
    let n = new Box<Text> { v: Text { t: "a", n: 7 } };
    println(n.take().n, n.v.n);
    let s = new Box<str> { v: f"s{3}" };
    println(s.take());
    let c = new Box<Color> { v: Color.Green };
    println(c.take() == Color.Green);
    let p = new Box<ptr> { v: null };
    println(p.take() == null);
}"#;
    let source = format!("{HEAD}{main}");
    runs("own_plain_taken", &source, "text 1 true\ntext 2\n7 0\ns3\ntrue\ntrue\n");
    runs_everywhere("own_plain_modes", &source, "text 1 true\ntext 2\n7 0\ns3\ntrue\ntrue\n");
}

/// A move leaves zero, which is no variant of `Level`: such a struct is copied.
#[test]
fn a_struct_with_an_enum_without_zero_keeps_its_value() {
    let source = r#"
enum Level { Low = 1, High = 2 }
struct P { l: Level; n: int; }
struct Box<T> { own v: T; }
impl<T> Box<T> { fn take(self) -> T { return move self.v; } }
fn main() {
    let b = new Box<P> { v: P { l: Level.High, n: 3 } };
    let x = b.take();
    println(x.n, x.l == Level.High, b.v.l == Level.High);
}"#;
    runs_everywhere("own_plain_level", source, "3 true true\n");
}
