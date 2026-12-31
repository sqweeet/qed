//! `self: P` takes a copy. Through a `*P` it is a copy of what `p[0]` names.
//! The C backend passed the pointer itself, which is not valid C.
use super::backend_audit::check_all;
use super::prover_audit::{proves, refuses};
use super::*;

const P: &str = "struct P { x: int; y: int; }
impl P {
    fn see(self: P) -> int requires self.x > 0 ensures result == self.x { return self.x; }
    fn bump(self: P) -> int { self.x += 1; return self.x; }
    fn plus(self: P, n: int) -> int ensures result == self.x + n { return self.x + n; }
    fn me(self: P) -> P { self.x += 100; return self; }
    fn chain(self: P) -> int { return self.plus(1) + self.me().plus(2); }
}
fn hit(p: *P) -> int ensures result == 1 { p.x = 7; return 1; }
";

#[test]
fn a_method_gets_a_copy_through_a_pointer() {
    let source = format!(
        "import std.vec;\n{P}
fn side(p: *P) -> *P {{ print(\"once \"); return p; }}
let g: *P = new P {{ x: 5, y: 6 }};
fn main() {{
    let p = new P {{ x: 1, y: 2 }};
    println(p.see(), p.bump(), p.x, p.me().x, p.x, p.chain());
    println(side(p).plus(4));
    println(p.plus(hit(p)), p.x);
    println(g.me().x, g.x, [p][0].plus(1));
    let v = new_vec<*P>();
    v.push(new P {{ x: 9, y: 0 }});
    println(v[0].bump(), v[0].x);
    let w = P {{ x: 3, y: 0 }};
    println(w.bump(), w.x, w.me().chain());
}}\n"
    );
    check_all("self_value", &source, "1 2 1 101 1 105\nonce 5\n2 7\n105 5 8\n10 9\n4 3 309\n");
}

#[test]
fn generic_types_and_parts_that_the_object_owns() {
    check_all(
        "self_value_parts",
        "struct K { n: int; }
struct N { s: str; own k: *K; own l: int[]; }
impl N {
    fn sum(self: N) -> int { return self.k.n + self.l.len + self.s.len; }
    fn key(self: N) -> *K { return self.k; }
}
struct B<T> { v: T; n: int; }
impl<T> B<T> { fn count(self: B<T>) -> int { return self.n; } fn get(self: B<T>) -> T { return self.v; } }
fn made(n: int) -> *N { return new N { s: \"ab\".clone(), k: new K { n: n }, l: [1, 2] }; }
fn main() {
    let i = 0;
    while i < 100 { made(i).sum(); i += 1; }
    let m = made(8);
    println(m.sum(), m.sum(), m.key().n, m.s, made(3).sum());
    let a = new B<int> { v: 4, n: 2 };
    let b = new B<str> { v: \"hi\", n: 7 };
    println(a.count(), a.get(), b.count(), b.get());
}\n",
        "12 12 8 ab 7\n2 4 7 hi\n",
    );
}

/// The copy is no index into an array: `own a: *T` stays one object, which
/// is freed and cloned with everything it owns.
#[test]
fn a_method_call_makes_no_buffer() {
    let program = |own: &str| {
        format!(
            "struct K {{ n: int; }}
struct A {{ x: int; own k: *K; }}
impl A {{ fn see(self: A) -> int {{ return self.x + self.k.n; }} }}
struct Pair<T> {{ own a: *T; n: int; }}
fn main() {{
    let p = new Pair<A> {{ a: new A {{ x: 1, k: new K {{ n: 2 }} }}, n: 1 }};
    let c = p.clone();
    c.a.k.n = 5;
    println(p.a.see(), {own});
}}\n"
        )
    };
    check_all("self_value_buffer", &program("c.a.see()"), "3 6\n");
    // A written index still says that there may be an array.
    let error = prover_audit::verify(&program("c.a[0].x"), qed::prover::VerifyMode::Hybrid).expect_err("an index");
    assert_eq!(error.code, "E0317", "{error}");
}

/// The compiler itself calls these methods.
#[test]
fn methods_with_a_meaning_take_a_copy_too() {
    check_all(
        "self_value_known",
        "import std.map;
struct P { x: int; }
impl P {
    fn equals(self: P, o: P) -> bool { return self.x % 10 == o.x % 10; }
    fn hash(self: P) -> int { return self.x % 10; }
    fn to_str(self: P) -> str { return f\"P{self.x}\"; }
}
struct C { x: int; }
impl C { fn clone(self: C) -> *C { return new C { x: self.x + 1 }; } }
fn main() {
    let p = new P { x: 3 };
    let q = new P { x: 13 };
    println(p[0] == q[0], p.equals(q[0]), p[0], p, p.to_str(), new C { x: 3 }.clone().x);
    let m = new_map<P, int>();
    m[p[0]] = 5;
    println(m[q[0]]);
}\n",
        "true true P3 P3 P3 4\n5\n",
    );
}

/// `p[0]` is the struct that `p` leads to, so its fields are known.
#[test]
fn the_prover_knows_the_copy() {
    let main = |body: &str| format!("{P}fn main() {{ let p = new P {{ x: 1, y: 2 }}; {body} }}\n");
    proves("known fields", &main("let a = p.see(); p.bump(); prove(a == 1 && p.x == 1); println(a);"), "1\n");
    proves("a copy", &main("let v = p[0]; v.x = 6; prove(p.x == 1 && v.x == 6); println(v.see());"), "6\n");
    proves("in place", &main("let q = p; p[0].x = 5; prove(q.x == 5 && q.y == 2); println(q.x);"), "5\n");
    let param = format!("{P}fn f(p: *P) -> int requires p.x > 0 {{ return p.see() + p[0].see(); }}\nfn main() {{ println(f(new P {{ x: 2, y: 0 }})); }}\n");
    // The sum may leave the range of `int`, but nothing asks for it.
    proves("a parameter", &param, "4\n");

    for (name, code, body) in [
        ("a change of the copy", "E0400", "p.bump(); prove(p.x == 2);"),
        ("a broken requires", "E0402", "p.x = 0; p.see();"),
        ("an earlier value", "E0400", "let q = p; let v = p[0]; q[0].x = 3; prove(v.x == 3);"),
        ("a whole store", "E0400", "let q = p; p[0] = P { x: 8, y: 9 }; prove(q.x == 1);"),
        ("a later argument", "E0400", "let a = p.plus(hit(p)); prove(a == 8);"),
    ] {
        refuses(name, code, &main(body));
    }
    let same = format!("{P}fn f(p: *P, q: *P) requires p.x == 1 {{ q[0].x = 3; prove(p.x == 1); }}\nfn main() {{ let p = new P {{ x: 1, y: 2 }}; f(p, p); }}\n");
    refuses("two names", "E0400", &same);
    let cast = format!("{P}struct G {{ a: int; b: int; }}\nfn main() {{ let p = new P {{ x: 1, y: 2 }}; let g = p as *G; let v = g[0]; prove(v.a == 2); }}\n");
    refuses("another type", "E0400", &cast);
}

#[test]
fn null_and_wrong_receivers_are_errors() {
    let cases = [
        ("E0409", "fn main() { let p: *P = null; println(p.bump()); }", "null pointer dereference"),
        (
            "E0301",
            "struct Q { a: int; b: int; c: int; }\nimpl P { fn far(self: *Q) -> int { return self.c; } }\nfn main() { println(new P { x: 1, y: 2 }.far()); }",
            "'P.far' takes a '*Q' as 'self'",
        ),
        (
            "E0301",
            "struct Q { a: int; b: int; c: int; }\nimpl P { fn far(self: Q) -> int { return self.c; } }\nfn main() { let p = P { x: 1, y: 2 }; println(p.far()); }",
            "'P.far' takes a 'Q' as 'self'",
        ),
        ("E0301", "impl P { fn far(self: int) -> int { return self; } }\nfn main() { let p = new P { x: 1, y: 2 }; println(p.far()); }", "takes a 'int'"),
        (
            "E0406",
            "struct O { own l: int[]; }\nimpl O { fn end(own self: O) -> int { return self.l.len; } }\nfn main() { let o = new O { l: [1] }; println(o.end()); }",
            "write `own self` without a type",
        ),
        (
            "E0326",
            "interface S { fn area(self) -> int; }\nimpl S for P { fn area(self: P) -> int { return self.x; } }\nfn main() { }",
            "found `fn area(self: P) -> int`",
        ),
    ];
    for (code, rest, part) in cases {
        let error = prover_audit::verify(&format!("{P}{rest}\n"), qed::prover::VerifyMode::Hybrid).expect_err(rest);
        assert_eq!(error.code, code, "{rest}: {error}");
        assert!(error.to_string().contains(part) || error.hint.as_deref().is_some_and(|h| h.contains(part)), "{rest}: {error}");
    }
}
