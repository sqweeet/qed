//! Pointers to an object that borrows a string, on every way that a pointer can
//! take. Such an object often has no owner, because it was created inside a
//! plain field, so nothing but the pointer leads to the borrow.

use super::{rejected, runs_unowned};

const HEAD: &str = r#"
import std.vec { Vec, new_vec };
import std.map { Map, new_map };
import std.thread { spawn_with, new_mutex };
struct C { own s: str; }
struct E { t: str; n: *E; }
struct V { e: *E; }
struct B { it: *E; two: *E; }
struct W { e: *E; f: *E; v: V; b: *B; }
struct O { own w: *W; }
struct Bx<T> { v: T; }
enum K { None, One(*E), Has(*W) }
interface G { fn give(self, o: *W); fn get(self) -> *E; }
impl G for W { fn give(self, o: *W) { o.e = self.e; } fn get(self) -> *E { return self.e; } }
fn grow(c: *C) { c.s = c.s + "1"; }
fn none() -> *W { return new W { e: null, f: null, v: V { e: null }, b: null }; }
fn full(s: str) -> *W { return new W { e: new E { t: s, n: null }, f: null, v: V { e: null }, b: null }; }
fn of_local(s: str) -> *E { let w = full(s); return w.e; }
fn of(w: *W) -> *E { return w.e; }
fn two(w: *W) -> (*E, int) { return (w.e, 1); }
fn same<T>(x: T) -> T { return x; }
fn put<T>(b: *Bx<T>, x: T) { b.v = x; }
fn pass(to: *W, w: *W) { to.e = w.e; }
fn pass_e(to: *W, e: *E) { to.e = e; }
fn pass_deep(to: *W, w: *W) { pass_e(to, w.e); }
fn eat(to: *W, own w: *W) { to.e = w.e; }
fn unbox(w: *W) { w.e = w.b.it; }
fn link(w: *W) { w.e.n = w.f; }
fn many(s: str) -> *E { let w = none(); for i in 0..3 { w.e = new E { t: s, n: w.e }; } return w.e; }
"#;

/// Only for programs about it: a variable of the module may lead to every `E`.
const GLOBAL: &str = "
let g: *W = new W { e: null, f: null, v: V { e: null }, b: null };
fn keep(w: *W) { g.e = w.e; }
";

/// Name, what happens to the pointer, and how it is read after that.
const WAYS: &[(&str, &str, &str)] = &[
    ("local", "let k = w.e;", "println(k.t);"),
    ("field", "b.e = w.e;", "println(b.e.t);"),
    ("new_object", "let d = new B { it: w.e, two: null };", "println(d.it.t);"),
    ("own_field", "let o = new O { w: full(c.s) };", "println(o.w.e.t);"),
    ("own_field_new", "let o = new O { w: new W { e: new E { t: c.s, n: null }, f: null, v: V { e: null }, b: null } };", "println(o.w.e.t);"),
    ("own_field_store", "let o = new O { w: null }; o.w = w;", "println(o.w.e.t);"),
    ("own_field_moved", "let o = new O { w: w }; let x = move o.w;", "println(x.e.t);"),
    ("own_field_copy", "let o = new O { w: w }; b.e = o.w.e;", "println(b.e.t);"),
    ("element", "let v = new *E[2]; v[0] = w.e;", "println(v[0].t);"),
    ("literal", "let v = [w.e];", "println(v[0].t);"),
    ("vec", "let v = new_vec<*W>(); v.push(none()); v[0].e = w.e;", "println(v[0].e.t);"),
    ("vec_holder", "let v = new_vec<*W>(); v.push(w); b.e = v[0].e;", "println(b.e.t);"),
    ("vec_pop", "let v = new_vec<*W>(); v.push(w); let x = v.pop(); b.e = x.e;", "println(b.e.t);"),
    ("map", "let m = new_map<str, *W>(); m.insert(\"a\", w); b.e = m[\"a\"].e;", "println(b.e.t);"),
    ("payload", "let k = K.One(w.e);", "match k { K.One(x) => { println(x.t); } _ => {} }"),
    ("payload_holder", "let k = K.Has(w);", "match k { K.Has(x) => { println(x.e.t); } _ => {} }"),
    ("option", "let k: Option<*E> = Option.Some(w.e);", "match k { Option.Some(x) => { println(x.t); } _ => {} }"),
    ("tuple", "let k = (w.e, 1);", "println(k.0.t);"),
    ("tuple_returned", "let (k, i) = two(w);", "println(k.t);"),
    ("capture", "let f = fn() { println(w.e.t); };", "f();"),
    ("capture_copy", "let k = w.e; let f = fn() { println(k.t); };", "f();"),
    ("closure_stores", "let f = fn() { b.e = w.e; }; f();", "println(b.e.t);"),
    ("closure_returns", "let f = fn() -> *E { return w.e; }; let k = f();", "println(k.t);"),
    ("returned", "let k = of(w);", "println(k.t);"),
    ("returned_from_local", "let k = of_local(c.s);", "println(k.t);"),
    ("parameter", "pass(b, w);", "println(b.e.t);"),
    ("parameter_deep", "pass_deep(b, w);", "println(b.e.t);"),
    ("parameter_own", "eat(b, w);", "println(b.e.t);"),
    ("callee_moves_it", "let e = new E { t: c.s, n: null }; let x = none(); x.b = new B { it: e, two: e }; unbox(x);", "println(x.e.t);"),
    ("method", "w.give(b);", "println(b.e.t);"),
    ("interface", "let i: G = w; i.give(b);", "println(b.e.t);"),
    ("interface_returns", "let i: G = w; b.e = i.get();", "println(b.e.t);"),
    ("generic", "let q = new Bx<*E> { v: null }; put(q, w.e);", "println(q.v.t);"),
    ("generic_returns", "b.e = same(w.e);", "println(b.e.t);"),
    ("function_value", "let h: fn(*W, *W) -> void = pass; h(b, w);", "println(b.e.t);"),
    ("value", "let v = V { e: w.e }; let z = v; b.v = z;", "println(b.v.e.t);"),
    ("one_deeper", "b.f = new E { t: \"x\", n: w.e };", "println(b.f.n.t);"),
    ("branch", "let k = if c.s.len > 0 { w.e } else { null }; b.e = k;", "println(b.e.t);"),
    ("loop", "for i in 0..2 { b.e = w.e; }", "println(b.e.t);"),
    ("holder_ends", "if c.s != \"\" { let x = full(c.s); b.e = x.e; }", "println(b.e.t);"),
    ("holder_replaced", "let k = w.e; w = none(); b.e = k;", "println(b.e.t);"),
    ("list", "let h = many(c.s); b.e = h.n;", "println(b.e.t);"),
];

fn body(way: &str, release: &str, read: &str) -> String {
    format!("let c = new C {{ s: f\"c{{0}}\" }}; let w = full(c.s); let b = none(); {way} {release} {read}")
}

#[test]
fn a_borrow_is_known_wherever_the_pointer_goes() {
    for (name, way, read) in WAYS {
        let main = body(way, "grow(c);", read);
        rejected(&format!("travels_{name}"), &format!("{HEAD}fn main() {{ {main} }}\n"), "E0406", &[]);
    }
}

/// The nearest valid forms: nothing is released, or nothing was borrowed.
#[test]
fn the_same_ways_are_open_to_valid_pointers() {
    let (mut source, mut calls, mut expected) = (HEAD.to_string(), String::new(), String::new());
    // GUIDE.md names a closure that stores the pointer as a known limit.
    for (name, way, read) in WAYS.iter().filter(|way| way.0 != "closure_stores") {
        source += &format!("fn a_{name}() {{ {} }}\n", body(way, "", read));
        source += &format!("fn b_{name}() {{ {} }}\n", body(way, "grow(c);", read).replace("(c.s)", "(\"z\")").replace("t: c.s", "t: \"z\""));
        calls += &format!("a_{name}(); b_{name}(); ");
        expected += "c0\nz\n";
    }
    runs_unowned("travels_valid", &format!("{source}fn main() {{ {calls}}}\n"), &expected);
}

/// Nothing that outlives the string may lead to it, released or not.
#[test]
fn a_borrow_does_not_get_into_module_variables_and_threads() {
    for (name, code, way) in [
        ("module", "E0406", "g.e = w.e;"),
        ("module_callee", "E0406", "keep(w);"),
        ("module_later", "E0406", "g.e = new E { t: \"\", n: null }; g.e.n = w.e; grow(c); println(g.e.n.t);"),
        ("module_late", "E0406", "let e = new E { t: c.s, n: null }; g.e = new E { t: \"\", n: null }; grow(c); g.e.n = e; println(g.e.n.t);"),
        ("mutex", "E0420", "let m = new_mutex<*W>(w); grow(c); let l = m.lock(); println(l.value.e.t);"),
        ("thread", "E0420", "let t = spawn_with(fn(x: *W) -> int { println(x.e.t); return 1; }, w); grow(c); println(t.join());"),
    ] {
        rejected(&format!("travels_{name}"), &format!("{HEAD}{GLOBAL}fn main() {{ {} }}\n", body(way, "", "")), code, &[]);
    }
    runs_unowned(
        "travels_module_valid",
        &format!("{HEAD}{GLOBAL}fn main() {{ let w = full(\"z\"); keep(w); println(g.e.t); g.e = new E {{ t: \"y\", n: w.e }}; println(g.e.t, g.e.n.t); }}\n"),
        "z\ny z\n",
    );
}
