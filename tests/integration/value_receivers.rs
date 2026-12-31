//! `q.p.up()` gives the method the address of a struct that is stored by value.
//! It looks like a value of numbers, so a contract could change it (`E0411`).
use super::backend_audit::check_all;
use super::prover_audit::{refuses, verify};
use super::*;

const WORLD: &str = "import std.vec;
import std.map;
struct P { x: int; }
impl P {
    fn up(self: *P) -> bool { self.x += 1; return self.x > 0; }
    fn see(self: *P) -> bool { return self.x > 0; }
    fn copied(self: P) -> bool { self.x += 1; return self.x > 0; }
    fn me(self: *P) -> *P { return self; }
}
interface Up { fn go(self) -> bool; }
impl Up for P { fn go(self) -> bool { self.x += 1; return self.x > 0; } }
struct B { p: P; k: int; }
struct C { b: B; k: int; }
struct T { t: (int, P); }
struct A { ps: P[]; own v: *Vec<P>; own m: *Map<int, P>; }
struct G<T> { v: T; }
impl<T> G<T> { fn same(self: *G<T>) -> *G<T> { return self; } }
extern struct X { a: int; b: int; }
impl X { fn up(self: *X) -> bool { self.a += 1; return true; } }
struct Y { x: X; own ys: int[]; }
let gp: P = P { x: 1 };
let ga: P[] = [P { x: 1 }];
fn through(p: *P) -> bool { return p.up(); }
fn gen<T: Up>(v: T) -> bool { return v.go(); }
fn made() -> *A {
    let v = new_vec<P>(); v.push(P { x: 1 });
    let m = new_map<int, P>(); m.insert(1, P { x: 1 });
    return new A { ps: [P { x: 1 }], v: move v, m: move m };
}
";

/// The type of `o`, a value, an expression that changes it, and what changes.
const CHANGES: &[(&str, &str, &str, &str)] = &[
    ("*B", "new B { p: P { x: 1 }, k: 0 }", "o.p.up()", "o.p.x"),
    ("*C", "new C { b: B { p: P { x: 1 }, k: 0 }, k: 0 }", "o.b.p.up()", "o.b.p.x"),
    ("C[]", "[C { b: B { p: P { x: 1 }, k: 0 }, k: 0 }]", "o[0].b.p.up()", "o[0].b.p.x"),
    ("P[]", "[P { x: 1 }]", "o[0].up()", "o[0].x"),
    ("*Vec<P>", "made().v.clone()", "o[0].up()", "o[0].x"),
    ("*A", "made()", "o.ps[0].up()", "o.ps[0].x"),
    ("*A", "made()", "o.v[0].up()", "o.v[0].x"),
    ("*A", "made()", "o.m[1].up()", "o.m[1].x"),
    ("*T", "new T { t: (1, P { x: 1 }) }", "o.t.1.up()", "o.t.1.x"),
    ("(int, P)[]", "[(1, P { x: 1 })]", "o[0].1.up()", "o[0].1.x"),
    ("*G<P>", "new G { v: P { x: 1 } }", "o.same().v.up()", "o.v.x"),
    ("*Y", "new Y { x: X { a: 1, b: 2 }, ys: [1] }", "o.x.up()", "o.x.a"),
    ("*B", "new B { p: P { x: 1 }, k: 0 }", "through(o.p.me())", "o.p.x"),
    ("*B", "new B { p: P { x: 1 }, k: 0 }", "o.p.go()", "o.p.x"),
    ("*B", "new B { p: P { x: 1 }, k: 0 }", "gp.up()", "gp.x"),
    ("*B", "new B { p: P { x: 1 }, k: 0 }", "ga[0].up()", "ga[0].x"),
];

#[test]
fn a_method_that_changes_a_value_struct_is_refused() {
    // Each of them does change something, so that no case is about nothing.
    let mut calls = String::from(WORLD);
    let mut main = String::new();
    for (i, (ty, value, call, seen)) in CHANGES.iter().enumerate() {
        calls += &format!("fn f{i}(o: {ty}) -> int {{ let before = {seen}; let r = {call}; return if r {{ {seen} - before }} else {{ 0 }}; }}\n");
        main += &format!("    println(f{i}({value}));\n");
    }
    check_all("value_receivers", &format!("{calls}fn main() {{\n{main}}}\n"), &"1\n".repeat(CHANGES.len()));

    for (ty, value, call, _) in CHANGES {
        for contract in [
            format!("fn f(o: {ty}) requires {call} {{ }}\nfn main() {{ f({value}); }}"),
            format!("fn f(o: {ty}) ensures {call} {{ }}\nfn main() {{ f({value}); }}"),
            format!("fn h(o: {ty}) -> bool {{ return {call}; }}\nfn g(o: {ty}) -> bool requires h(o) {{ return true; }}\nfn f(o: {ty}) requires g(o) {{ }}\nfn main() {{ f({value}); }}"),
            format!("fn main() {{ let o = {value}; prove({call}); }}"),
            format!("fn main() {{ let o = {value}; let i = 0; while i < 2 invariant {call} {{ i += 1; }} }}"),
        ] {
            let error = verify(&format!("{WORLD}{contract}\n"), VerifyMode::Hybrid).expect_err(&contract);
            assert_eq!(error.code, "E0411", "{contract}: {error}");
        }
    }
    // A variable that holds the struct itself, and one that a closure shares.
    for main in [
        "let p = P { x: 1 }; prove(p.up());",
        "let p = P { x: 1 }; let f = fn() -> bool => p.up(); prove(f());",
        "let t = (1, P { x: 1 }); prove(t.1.up());",
    ] {
        refuses(main, "E0411", &format!("{WORLD}fn main() {{ {main} }}\n"));
    }
}

/// It read behind the end of `xs`: the `requires` moved the index.
#[test]
fn a_nested_contract_cannot_move_an_index() {
    let source = "struct P { x: int; }
impl P { fn up(self: *P) -> bool { self.x += 1; return self.x > 0; } }
struct Q { p: P; own xs: int[]; }
fn g(q: *Q) -> bool requires q.p.up() { return q.p.x > 0; }
fn f(q: *Q) -> int requires g(q) { return 1; }
fn main() { let q = new Q { p: P { x: [2][0] }, xs: [1, 2, 3] }; if q.p.x == 2 { let k = f(q); println(q.xs[q.p.x], k); } }
";
    let error = verify(source, VerifyMode::Hybrid).expect_err("accepted");
    assert!(error.to_string().contains("'P.up' changes the field 'P.x' at main.qed:2"), "{error}");
}

/// A copy is not the object, also if it holds text of the object.
#[test]
fn a_contract_may_change_its_own_copy() {
    let source = format!("{WORLD}
struct N {{ s: str; k: int; }}
impl N {{ fn up(self: *N) -> bool {{ self.k += 1; return self.k > 0; }} fn long(self: *N) -> bool {{ return self.s.len > 0; }} }}
struct H {{ n: N; }}
fn local(b: *B, ps: P[]) -> bool {{ let c = b.p; let d = ps[0]; let e = P {{ x: 4 }}; return c.up() && d.up() && e.up() && c.me().up() && ps[0].copied() && b.p.see(); }}
fn each(ps: P[]) -> bool {{ let n = 0; for p in ps {{ p.up(); n += 1; }} return n > 0; }}
fn text(h: *H, ns: N[]) -> bool {{ let c = h.n; for n in ns {{ if !n.up() {{ return false; }} }} let all = [h.n]; return c.up() && c.long() && all[0].up(); }}
fn fresh(p: P) -> bool {{ let b = new B {{ p: p, k: 0 }}; let v = new_vec<P>(); v.push(p); return b.p.up() && v[0].up() && gen(b.p); }}
fn f(b: *B, ps: P[], h: *H, ns: N[]) -> int
    requires local(b, ps) requires each(ps) requires text(h, ns) requires fresh(b.p)
{{ return b.p.x + ps[0].x + h.n.k + ns[0].k; }}
fn main() {{ println(f(new B {{ p: P {{ x: 1 }}, k: 0 }}, [P {{ x: 1 }}], new H {{ n: N {{ s: \"a\", k: 1 }} }}, [N {{ s: \"b\", k: 1 }}])); }}\n");
    check_all("value_copies", &source, "4\n");
}
