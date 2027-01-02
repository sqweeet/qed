//! One part of an object is replaced and another part is used after that. The
//! two may be the same memory, and only a caller further up can tell.

use super::{rejected, runs};

const TYPES: &str = r#"struct C { own s: str; }
struct E { c: *C; t: str; next: *E; }
struct W { e: *E; }
struct X { w: *W; }
fn k(e: *E) { e.c.s = e.c.s + "1"; println(e.t); }
"#;

const VALUES: &str = r#"let c = new C { s: "a" + "b" }; let d = new C { s: "x" + "y" }; let u = "q" + "r";"#;

/// `$T` stands for memory that the callee releases first, or for other memory.
type Case = (&'static str, &'static str, (&'static str, &'static str), &'static str);

fn check(group: &str, cases: &[Case]) {
    for (index, (functions, body, (shared, apart), expected)) in cases.iter().enumerate() {
        let program = |text: &str| {
            let body = body.replace("$T", text);
            format!("{TYPES}{functions}\nfn main() {{ {VALUES} {body} println(c.s, d.s, u); }}\n")
        };
        rejected(&format!("{group}_{index}"), &program(shared), "E0406", &["may release"]);
        runs(&format!("{group}_{index}"), &program(apart), expected);
    }
}

#[test]
fn the_parts_of_one_object() {
    check("clash_one_object", &[
        (
            r#""#,
            r#"let e = new E { c: c, t: u, next: null }; e.t = $T; k(e); println(e.c.s);"#,
            ("c.s", "u"),
            "qr\nab1\nab1 xy qr\n",
        ),
        (
            r#"fn link(e: *E, t: str) { e.t = t; }"#,
            r#"let e = new E { c: c, t: "", next: null }; link(e, $T); k(e);"#,
            ("c.s", "u"),
            "qr\nab1 xy qr\n",
        ),
        (
            r#""#,
            r#"let e = new E { c: c, t: $T, next: null }; k(e);"#,
            ("c.s", "u"),
            "qr\nab1 xy qr\n",
        ),
        (
            r#""#,
            r#"let e = new E { c: c, t: $T, next: null }; let f = new E { c: c, t: "", next: null }; k(e); println(f.t);"#,
            ("c.s", "u"),
            "qr\n\nab1 xy qr\n",
        ),
        (
            r#"fn two(a: *E, b: *E) { a.c.s = a.c.s + "1"; println(b.t); }"#,
            r#"let e = new E { c: c, t: $T, next: null }; two(e, e);"#,
            ("c.s", "u"),
            "qr\nab1 xy qr\n",
        ),
    ]);
}

#[test]
fn two_plain_fields_may_lead_to_the_same_memory() {
    check("clash_two_fields", &[
        (
            r#"fn two(a: *E, b: *E) { a.c.s = a.c.s + "1"; println(b.t); }"#,
            r#"let e = new E { c: c, t: "", next: null }; let f = new E { c: d, t: $T, next: null }; two(e, f); println(e.t, f.t);"#,
            ("c.s", "u"),
            "qr\n qr\nab1 xy qr\n",
        ),
        (
            r#"fn two(a: *E, b: *E) { a.c.s = a.c.s + "1"; println(b.t); } struct Y { a: *E; b: *E; } fn g(y: *Y) { two(y.a, y.b); }"#,
            r#"let e = new E { c: c, t: "", next: null }; let f = new E { c: d, t: $T, next: null }; let y = new Y { a: e, b: f }; println(e.t, f.t, y.a.t); g(y);"#,
            ("c.s", "u"),
            " qr \nqr\nab1 xy qr\n",
        ),
        (
            r#"struct R { t: str; } struct Z { c: *C; r: *R; } fn g(z: *Z) { z.c.s = z.c.s + "1"; println(z.r.t); }"#,
            r#"let r = new R { t: $T }; let z = new Z { c: c, r: r }; println(r.t, z.r.t); g(z);"#,
            ("c.s", "u"),
            "qr qr\nqr\nab1 xy qr\n",
        ),
        (
            r#"struct R { t: str; } struct Z { c: *C; r: *R; } fn a(c: *C) { c.s = "n" + "m"; } fn b(r: *R) { println(r.t); } fn g(z: *Z) { a(z.c); b(z.r); }"#,
            r#"let r = new R { t: $T }; let z = new Z { c: c, r: r }; println(r.t, z.r.t); g(z);"#,
            ("c.s", "u"),
            "qr qr\nqr\nnm xy qr\n",
        ),
        (
            r#"struct R { t: str; } struct Z { c: *C; r: *R; } fn g(z: *Z) { let t = z.r.t; z.c.s = "n" + "m"; println(t); }"#,
            r#"let r = new R { t: $T }; let z = new Z { c: c, r: r }; println(r.t, z.r.t); g(z);"#,
            ("c.s", "u"),
            "qr qr\nqr\nnm xy qr\n",
        ),
        (
            r#"struct R { c: *C; } struct Z { b: *B; r: *R; } struct B { own c: *C; } fn g(z: *Z) { z.b.c = new C { s: "n" + "m" }; println(z.r.c.s); }"#,
            r#"let b = new B { c: new C { s: "i" + "j" } }; let r = new R { c: $T }; let z = new Z { b: b, r: r }; println(r.c.s, z.r.c.s); g(z); println(b.c.s);"#,
            ("b.c", "d"),
            "xy xy\nxy\nnm\nab xy qr\n",
        ),
        (
            r#""#,
            r#"let t = $T; let a = fn() { c.s = c.s + "1"; }; let b = fn() { println(t); }; let g = fn() { a(); b(); }; g();"#,
            ("c.s", "u"),
            "qr\nab1 xy qr\n",
        ),
    ]);
}

#[test]
fn the_caller_of_the_caller_decides() {
    check("clash_levels", &[
        (
            r#"fn g(w: *W) { k(w.e); } fn h(x: *X) { g(x.w); }"#,
            r#"let e = new E { c: c, t: $T, next: null }; let w = new W { e: e }; let x = new X { w: w }; println(e.t, w.e.t, x.w.e.t); h(x);"#,
            ("c.s", "u"),
            "qr qr qr\nqr\nab1 xy qr\n",
        ),
        (
            r#"fn r(e: *E) { e.c.s = e.c.s + "1"; println(e.t); if e.next != null { r(e.next); } }"#,
            r#"let f = new E { c: d, t: $T, next: null }; let e = new E { c: c, t: "", next: f }; println(e.t, f.t); r(e);"#,
            ("c.s", "u"),
            " qr\n\nqr\nab1 xy1 qr\n",
        ),
        (
            r#"fn r1(e: *E) { e.c.s = e.c.s + "1"; if e.next != null { r2(e.next); } } fn r2(e: *E) { println(e.t); if e.next != null { r1(e.next); } }"#,
            r#"let f = new E { c: d, t: $T, next: null }; let e = new E { c: c, t: "", next: f }; println(e.t, f.t); r1(e);"#,
            ("c.s", "u"),
            " qr\nqr\nab1 xy qr\n",
        ),
        (
            r#"struct L { own items: *Vec<*E>; } fn g(l: *L) { for e in l.items { k(e); } }"#,
            r#"let l = new L { items: new_vec() }; let e = new E { c: c, t: "", next: null }; let f = new E { c: d, t: $T, next: null }; l.items.push(e); l.items.push(f); g(l);"#,
            ("c.s", "u"),
            "\nqr\nab1 xy1 qr\n",
        ),
        (
            r#"fn g(w: *W, o: *E) { k(w.e); let v = w; v.e = o; k(w.e); }"#,
            r#"let e = new E { c: c, t: "", next: null }; let f = new E { c: d, t: $T, next: null }; let w = new W { e: e }; println(e.t, w.e.t, f.t); g(w, f);"#,
            ("c.s", "u"),
            "  qr\n\nqr\nab1 xy1 qr\n",
        ),
        (
            r#"fn k2(w: *W, o: *E) { k(w.e); w.e = o; } fn g(w: *W, o: *E) { k2(w, o); k2(w, o); }"#,
            r#"let e = new E { c: c, t: "", next: null }; let f = new E { c: d, t: $T, next: null }; let w = new W { e: e }; println(e.t, w.e.t, f.t); g(w, f);"#,
            ("c.s", "u"),
            "  qr\n\nqr\nab1 xy1 qr\n",
        ),
    ]);
}

#[test]
fn calls_through_values_and_other_types() {
    check("clash_indirect", &[
        (
            r#"fn g(w: *W, f: fn(*E) -> void) { f(w.e); }"#,
            r#"let e = new E { c: c, t: $T, next: null }; let w = new W { e: e }; println(e.t, w.e.t); g(w, k);"#,
            ("c.s", "u"),
            "qr qr\nqr\nab1 xy qr\n",
        ),
        (
            r#"struct O { f: fn(*E) -> void; w: *W; } fn g(o: *O) { o.f(o.w.e); }"#,
            r#"let e = new E { c: c, t: $T, next: null }; let w = new W { e: e }; println(e.t, w.e.t); let o = new O { f: k, w: w }; g(o);"#,
            ("c.s", "u"),
            "qr qr\nqr\nab1 xy qr\n",
        ),
        (
            r#"fn g(w: *W, f: closure(*E) -> void) { f(w.e); f(w.e); }"#,
            r#"let n = 1; let e = new E { c: c, t: $T, next: null }; let w = new W { e: e }; println(e.t, w.e.t); g(w, fn(e: *E) { n += 1; k(e); });"#,
            ("c.s", "u"),
            "qr qr\nqr\nqr\nab11 xy qr\n",
        ),
        (
            r#"struct V { t: str; n: int; } struct F { c: *C; v: V; } struct WF { f: *F; } fn kf(f: *F) { f.c.s = f.c.s + "1"; println(f.v.t); } fn g(w: *WF) { kf(w.f); }"#,
            r#"let f = new F { c: c, v: V { t: $T, n: 1 } }; let w = new WF { f: f }; println(f.v.t, w.f.v.t); g(w);"#,
            ("c.s", "u"),
            "qr qr\nqr\nab1 xy qr\n",
        ),
        (
            r#"struct F<A> { c: *C; v: A; } struct WF<A> { f: *F<A>; } fn kf<A>(f: *F<A>) { f.c.s = f.c.s + "1"; println(f.v); } fn g<A>(w: *WF<A>) { kf(w.f); }"#,
            r#"let f = new F<str> { c: c, v: $T }; let w = new WF<str> { f: f }; println(f.v, w.f.v); g(w);"#,
            ("c.s", "u"),
            "qr qr\nqr\nab1 xy qr\n",
        ),
    ]);
}

/// `w.items[i]`, `w.items[j]`, `w.part.a` and `w.part.b` share the field of
/// `w`, but they are different objects.
#[test]
fn objects_behind_one_field() {
    let head = r#"struct G { items: (*E)[]; }
struct Part { a: *E; b: *E; }
struct H { part: Part; }
fn use_first(e: *E) { println(e.t); e.c.s = e.c.s + "1"; }
"#;
    let objects = r#"let e = new E { c: c, t: u, next: null }; let f = new E { c: d, t: c.s, next: null };"#;
    let list = "let g = new G { items: [e, f] };";
    let pair = "let h = new H { part: Part { a: e, b: f } };";
    for (index, (function, body)) in [
        ("fn all(g: *G) { for i in 0..g.items.len { use_first(g.items[i]); } }", format!("{list} all(g);")),
        ("fn all(g: *G) { for i in 0..g.items.len { k(g.items[i]); } }", format!("{list} all(g);")),
        (
            "fn two(g: *G, i: int, j: int) { let n = g.items.len; if 0 <= i && i < n && 0 <= j && j < n { use_first(g.items[i]); use_first(g.items[j]); } }",
            format!("{list} two(g, 0, 1);"),
        ),
        ("fn both(h: *H) { use_first(h.part.a); use_first(h.part.b); }", format!("{pair} both(h);")),
    ]
    .into_iter()
    .enumerate()
    {
        let source = format!("{TYPES}{head}{function}\nfn main() {{ {VALUES} {objects} {body} }}\n");
        rejected(&format!("clash_one_field_{index}"), &source, "E0406", &["may release"]);
    }
}

/// `w.next.peer` and `w.next.next.peer` are read from the same field of `w`,
/// and that field has the type of both.
#[test]
fn objects_behind_a_list() {
    let head = r#"struct N { c: *C; t: str; own next: *N; peer: *N; }
fn use_first(n: *N) { println(n.t); n.c.s = n.c.s + "1"; }
"#;
    for (index, function) in [
        "fn g(w: *N) { if w.next == null || w.next.next == null { return; } use_first(w.next.peer); use_first(w.next.next.peer); }",
        "fn g(w: *N) { if w.next == null || w.next.next == null { return; } let p = w.next.peer; let q = w.next.next.peer; use_first(p); use_first(q); }",
        "fn g(w: *N) { let at = w.next; while at != null { use_first(at.peer); at = at.next; } }",
    ]
    .into_iter()
    .enumerate()
    {
        let body = r#"let a = new N { c: c, t: u, next: null, peer: null }; let b = new N { c: d, t: c.s, next: null, peer: null };
    let last = new N { c: null, t: "", next: null, peer: b };
    let w = new N { c: null, t: "", next: new N { c: null, t: "", next: last, peer: a }, peer: null };
    g(w);"#;
        let source = format!("{TYPES}{head}{function}\nfn main() {{ {VALUES} {body} }}\n");
        rejected(&format!("clash_list_{index}"), &source, "E0406", &["may release"]);
    }
}

/// Known limits of GUIDE.md, "Borrowing": both programs are harmless. What the
/// guide and the hint tell to write instead has to work.
#[test]
fn known_limits_have_a_way_out() {
    let closure = |again: &str, statements: &str| {
        format!(
            r#"fn main() {{
    let s = "a" + "b";
    let r = fn() -> int {{ return s.len; }};
    {again}
    let f = fn() -> int {{ {statements} return 1; }};
    println(f(), f());
    println(s);
}}
"#
        )
    };
    let again = "r = fn() -> int { return s.len; };";
    let direct = r#"s = s + f"{r()}";"#;
    rejected("clash_limit_closure", &closure(again, direct), "E0406", &["may release", "`let n = r();`"]);
    runs("clash_limit_closure", &closure(again, r#"let n = r(); s = s + f"{n}";"#), "1 1\nab23\n");
    // A closure that never changes is known, so this is no limit any more.
    runs("clash_known_closure", &closure("", direct), "1 1\nab23\n");

    let list = |own: &str| {
        format!(
            r#"struct C {{ own s: str; }}
struct N {{ c: *C; {own}text: str; own next: *N; peer: *N; }}
fn update(n: *N) {{ println(n.text); n.c.s = n.c.s + "1"; }}
fn walk(w: *N) {{ if w == null {{ return; }} update(w.peer); walk(w.next); }}
fn main() {{
    {VALUES}
    let a = new N {{ c: c, text: "p", next: null, peer: null }};
    let b = new N {{ c: d, text: u.clone(), next: null, peer: null }};
    let w = new N {{ c: null, text: "", next: new N {{ c: null, text: "", next: null, peer: b }}, peer: a }};
    walk(w);
    println(c.s, d.s, u, a.text, b.text);
}}
"#
        )
    };
    rejected("clash_limit_list", &list(""), "E0406", &["may release"]);
    runs("clash_limit_list", &list("own "), "p\nqr\nab1 xy1 qr p qr\n");
}
