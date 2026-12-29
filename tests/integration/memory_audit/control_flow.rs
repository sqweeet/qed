//! What a variable owns may depend on the path taken.

use super::{rejected, runs};

#[test]
fn strings_built_on_some_paths() {
    runs(
        "loop_from_literal",
        r#"
fn by_for(n: int) -> int { let s = ""; for i in 0..n { s = f"{s}{i},"; } println(s); return s.len; }
fn by_while(n: int) -> int { let s = ""; let i = 0; while i < n { s = s + "x"; i += 1; } println(s); return s.len; }
fn pad(n: int) -> str { let out = ""; let i = 0; while i < n { out = out + " "; i += 1; } return out; }
fn main() {
    println(by_for(0), by_for(3), by_while(0), by_while(3));
    println(f"[{pad(2)}]", f"[{pad(0)}]");
    let none: str = null;
    for i in 0..3 { none = f"v{i}"; }
    if none != null { println(none); }
}
"#,
        "\n0,1,2,\n\nxxx\n0 6 0 3\n[  ] []\nv2\n",
    );
    runs(
        "literal_or_built",
        r#"
fn label(i: int) -> str { if i == 0 { return "zero"; } return f"n-{i}"; }
fn pick(a: str) -> str { let r = f"default-{1}"; if a.len > 0 { r = a; } return r; }
fn main() {
    for i in 0..3 { println(label(i)); }
    let s = f"arg-{1}";
    let t = pick(s);
    println(t, s, pick(""));
    let m = "none";
    if s.len == 5 { m = f"value-{s}"; }
    println(m);
}
"#,
        "zero\nn-1\nn-2\narg-1 arg-1 default-1\nvalue-arg-1\n",
    );
}

#[test]
fn slices_and_pointers_owned_on_some_paths() {
    runs(
        "param_or_new",
        r#"
struct G { n: int; }
fn total(xs: int[], fallback: bool) -> int { let a = xs; if fallback { a = [1, 2, 3]; } let t = 0; for x in a { t += x; } return t; }
fn grow(xs: int[], n: int) -> int { let a = xs; let i = 0; while i < n { a = make int[8]; i += 1; } return a.len; }
fn main() {
    let v = [10, 20, 30];
    println(total(v, false), total(v, true), grow(v, 0), grow(v, 2));
    for x in v { print(x, ""); }
    println();
    let g = new G { n: 1 };
    let r = g;
    if v.len > 2 { r = new G { n: 2 }; }
    println(r.n, g.n);
}
"#,
        "60 6 3 8\n10 20 30 \n2 1\n",
    );
    runs(
        "own_parameter_replaced_on_one_path",
        r#"
struct N { n: int; }
fn node(own p: *N, q: *N, c: bool) { if c { p = q; } println(p.n); }
fn text(own s: str, c: bool) { if c { s = "lit"; } println(s); }
fn main() {
    let q = new N { n: 5 };
    node(new N { n: 1 }, q, true); node(new N { n: 2 }, q, false);
    text(f"a{1}", true); text(f"a{2}", false);
    println(q.n);
}
"#,
        "5\n2\nlit\na2\n5\n",
    );
    runs(
        "moved_on_one_path",
        r#"
struct B { x: int; }
fn eat(own b: *B) -> int { return b.x; }
fn early(c: bool) -> int { let b = new B { x: 7 }; if c { return eat(move b); } return b.x + 1; }
fn in_loop(n: int) -> int { let b = new B { x: 7 }; let r = 0; for i in 0..n { if i == 2 { r = eat(move b); break; } } return r; }
fn refill() -> int { let b = new B { x: 7 }; let t = 0; for i in 0..3 { if i == 1 { t += eat(move b); b = new B { x: i * 10 }; } t += b.x; } return t; }
fn main() { println(early(true), early(false), in_loop(5), in_loop(1), refill()); }
"#,
        "7 8 7 0 34\n",
    );
}

#[test]
fn values_gone_on_some_path_cannot_be_used() {
    let head = "struct B { x: int; }\nfn eat(own b: *B) -> int { return b.x; }\n";
    let bad = |name: &str, body: &str, code: &str, parts: &[&str]| {
        rejected(name, &format!("{head}{body}"), code, parts);
    };
    bad(
        "maybe_moved",
        "fn main() { let b = new B { x: 7 }; let n = 3; if n > 2 { println(eat(move b)); } println(b.x); }",
        "E0406",
        &["use of moved value 'b'", "may already be moved"],
    );
    bad(
        "moved_in_loop",
        "fn main() { let b = new B { x: 7 }; let t = 0; for i in 0..2 { t += eat(move b); } println(t); }",
        "E0406",
        &["use of moved value 'b'"],
    );
    bad(
        "freed_before_break",
        "fn main() { let b = new B { x: 7 }; let i = 0; while true { if i == 3 { free(b); break; } i += 1; } println(b.x); }",
        "E0406",
        &["use after free of 'b'"],
    );
    bad(
        "freed_before_continue",
        "fn main() { let xs = [1, 2]; let p = xs; for i in 0..4 { if i == 1 { free(xs); continue; } println(p.len); } }",
        "E0407",
        &["double free of 'xs'"],
    );
    bad(
        "alias_of_loop_variable",
        r#"fn main() { let prev = ""; let cur = f"line-{0}"; for i in 1..4 { cur = f"line-{i}"; println(prev); prev = cur; } }"#,
        "E0406",
        &["'prev' points to freed memory", "'cur' got a new value"],
    );
    bad(
        "replaced_before_break",
        r#"fn main() { let s = f"first-{1}"; let p = s; for i in 0..5 { if i == 2 { s = f"second-{2}"; break; } } println(p); }"#,
        "E0406",
        &["'p' points to freed memory", "'s' got a new value"],
    );
    bad(
        "borrow_from_two_owners",
        "fn main() { let a = [1, 2]; let b = [3, 4, 5]; let r = a; if b.len > 2 { r = b; } free(b); println(r[0]); }",
        "E0406",
        &["'r' points to freed memory", "'b' was freed"],
    );
    bad(
        "defer_reads_freed",
        "fn main() { let b = new B { x: 7 }; let q = b; if q.x == 7 { defer println(q.x); free(b); } }",
        "E0406",
        &["'q'"],
    );
}
