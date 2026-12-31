//! A plain pointer in a node that stays, to a node behind it that is freed.
//! What leads to the front (`prev`, `parent`) must stay valid.

use super::{rejected, runs_unowned};

const HEAD: &str = r#"
struct N { v: int; own next: *N; o: *N; }
struct L { own head: *N; tail: *N; }
fn n(v: int, own next: *N) -> *N { return new N { v: v, next: next, o: null }; }
fn mk() -> *L { return new L { head: n(1, n(2, n(3, null))), tail: null }; }
"#;

/// A list with `prev` and a tail.
const DOUBLE: &str = r#"
struct N { v: int; own next: *N; prev: *N; }
struct L { own head: *N; tail: *N; len: int; }
fn show(l: *L) { let c = l.tail; while c != null { print(c.v, ""); c = c.prev; } println(""); }
fn front(l: *L, v: int) { let n = new N { v: v, next: move l.head, prev: null }; if n.next != null { n.next.prev = n; } l.head = n; if l.tail == null { l.tail = l.head; } l.len += 1; }
fn evict(l: *L) { if l.tail == null { return; } let p = l.tail.prev; if p == null { l.head = null; } else { p.next = null; } l.tail = p; l.len -= 1; }
fn four() -> *L { let l = new L { head: null, tail: null, len: 0 }; for i in 0..4 { front(l, i); } return l; }
"#;

const TREE: &str = r#"
struct T { k: int; own l: *T; own r: *T; up: *T; }
struct R { own root: *T; }
fn insert(t: *R, k: int) { if t.root == null { t.root = new T { k: k, l: null, r: null, up: null }; return; } let c = t.root; while true { if k < c.k { if c.l == null { c.l = new T { k: k, l: null, r: null, up: c }; return; } c = c.l; } else { if c.r == null { c.r = new T { k: k, l: null, r: null, up: c }; return; } c = c.r; } } }
fn depth(c: *T) -> int { let d = 0; let x = c; while x != null { d += 1; x = x.up; } return d; }
fn find(t: *R, k: int) -> *T { let c = t.root; while c != null && c.k != k { if k < c.k { c = c.l; } else { c = c.r; } } return c; }
fn six() -> *R { let t = new R { root: null }; for k in [5, 2, 8, 1, 3, 9] { insert(t, k); } return t; }
"#;

fn refused(cases: &[(&str, &str, &str)]) {
    for (name, items, body) in cases {
        rejected(&format!("within_{name}"), &format!("{HEAD}{items}\nfn main() {{ {body} }}\n"), "E0406", &[]);
    }
}

fn accepted(head: &str, cases: &[(&str, &str, &str, &str)]) {
    for (name, items, body, expected) in cases {
        runs_unowned(&format!("within_{name}"), &format!("{head}{items}\nfn main() {{ {body} }}\n"), expected);
    }
}

#[test]
fn a_node_points_at_one_that_is_freed_behind_it() {
    refused(&[
        ("null", r#""#, r#"let l = mk(); l.head.o = l.head.next; l.head.next = null; println(l.head.o.v);"#),
        ("fresh", r#""#, r#"let l = mk(); l.head.o = l.head.next; l.head.next = n(7, null); println(l.head.o.v);"#),
        ("far", r#""#, r#"let l = mk(); l.tail = l.head.next.next; l.head.o = l.tail; l.head.next.next = null; println(l.head.o.v);"#),
        ("variable", r#""#, r#"let l = mk(); let h = l.head; h.o = h.next; h.next = null; println(l.head.o.v);"#),
        ("inline", r#"struct S { own head: *N; }"#, r#"let l = S { head: n(1, n(2, null)) }; l.head.o = l.head.next; l.head.next = null; println(l.head.o.v);"#),
    ]);
}

#[test]
fn another_function_cuts_links_or_reads() {
    refused(&[
        ("method", r#"impl L { fn cut(self) { if self.head != null { self.head.next = null; } } }"#, r#"let l = mk(); l.head.o = l.head.next; l.cut(); println(l.head.o.v);"#),
        ("read", r#"fn show(n: *N) { if n.o != null { println(n.o.v); } }"#, r#"let l = mk(); l.head.o = l.head.next; l.head.next = null; show(l.head);"#),
        ("link", r#"fn link(n: *N) { n.o = n.next; }"#, r#"let l = mk(); link(l.head); l.head.next = null; println(l.head.o.v);"#),
        ("aim", r#"fn aim(a: *N, b: *N) { a.o = b; }"#, r#"let l = mk(); aim(l.head, l.head.next.next); l.head.next.next = null; println(l.head.o.v);"#),
        ("closure", r#""#, r#"let l = mk(); l.head.o = l.head.next; [1, 2].each(fn(x: int) { l.head.next = null; }); println(l.head.o.v);"#),
        ("skip", r#"fn push(l: *L, v: int) { let n = new N { v: v, next: move l.head, o: null }; if n.next != null { n.o = n.next.next; } l.head = n; }"#, r#"let l = new L { head: null, tail: null }; push(l, 1); push(l, 2); push(l, 3); if l.head != null { l.head.next = null; if l.head.o != null { println(l.head.o.v); } }"#),
    ]);
}

#[test]
fn a_back_pointer_leads_behind_after_its_node_moved() {
    refused(&[
        ("new_front", r#""#, r#"let l = mk(); let x = n(9, null); x.o = l.head.next; x.next = move l.head; l.head = x; l.head.next.next = null; println(l.head.o.v);"#),
        ("reversed", r#""#, r#"let l = mk(); let c = l.head; while c.next != null { c.next.o = c; c = c.next; } let r: *N = null; let x = move l.head; while x != null { let y = move x.next; x.next = move r; r = move x; x = move y; } l.head = move r; l.head.next.next = null; println(l.head.next.o.v);"#),
        ("swapped", r#""#, r#"let l = mk(); let a = move l.head; let b = move a.next; b.o = a; a.o = b; a.next = move b; l.head = move a; l.head.next = null; println(l.head.o.v);"#),
        ("own_name", r#""#, r#"let l = mk(); let x = n(9, move l.head); x.next.o = x; let q = x.next.o; x.o = q.next.next; l.head = x; l.head.next.next = null; println(l.head.o.v);"#),
        ("loop", r#""#, r#"let l = mk(); let c = l.head; let p = l.head; while c != null { p.o = c; p = c; c = c.next; } l.head.next = null; println(l.head.o.v);"#),
        ("aside", r#""#, r#"let l = mk(); let k = mk(); l.head.next = n(7, null); l.head.next.o = k.head; l.head.o = l.head; k.head = null; println(l.head.next.o.v);"#),
        ("behind_again", r#""#, r#"let l = mk(); l.head.next.o = l.head.next.next; l.head.next.next = n(7, null); l.head.o = l.head.next; println(l.head.next.o.v);"#),
        ("put_back", r#""#, r#"let l = mk(); l.head.next.o = l.head.next.next; let x = move l.head.next; x.next = null; l.head.next = move x; l.head.o = l.head; println(l.head.next.o.v);"#),
        ("call_gives_it_back", r#""#, r#"let l = mk(); l.head.next.o = l.head.next.next; l.head.next.next = null; l.head.next = n(9, move l.head.next); l.head.o = l.head; println(l.head.next.next.o.v);"#),
        ("call_keeps_a_borrow", r#"fn w(k: *L) -> *N { let x = n(5, null); x.o = k.head; return x; }"#, r#"let l = mk(); let k = mk(); l.head.next = w(k); k.head = null; l.head.o = l.head; println(l.head.next.o.v);"#),
    ]);
}

#[test]
fn a_new_value_or_a_node_in_front_is_fine() {
    accepted(HEAD, &[
        ("reset", r#""#, r#"let l = mk(); l.head.o = l.head.next; l.head.next = null; l.head.o = null; println(l.head.o == null);"#, "true\n"),
        ("again", r#""#, r#"let l = mk(); l.head.o = l.head.next; l.head.next = n(7, null); l.head.o = l.head.next; println(l.head.o.v);"#, "7\n"),
        ("back", r#""#, r#"let l = mk(); l.head.next.o = l.head; l.head.next.next = null; println(l.head.next.o.v);"#, "1\n"),
        ("itself", r#""#, r#"let l = mk(); l.head.o = l.head; l.head.next = null; println(l.head.o.v);"#, "1\n"),
    ]);
}

#[test]
fn a_double_list_loses_its_end() {
    accepted(DOUBLE, &[
        ("evict", r#""#, r#"let l = four(); evict(l); show(l); front(l, 9); evict(l); show(l);"#, "1 2 3 \n2 3 9 \n"),
        ("lru_a", r#"fn touch(l: *L, c: *N) { let p = c.prev; if p == null { return; } let n = move p.next; p.next = move n.next; if p.next != null { p.next.prev = p; } else { l.tail = p; } n.prev = null; n.next = move l.head; n.next.prev = n; l.head = n; }"#, r#"let l = four(); touch(l, l.head.next.next); show(l); evict(l); show(l);"#, "0 2 3 1 \n2 3 1 \n"),
        ("lru_b", r#"fn touch(l: *L, c: *N) { let p = c.prev; if p == null { return; } let n = move p.next; let x = move n.next; if x != null { x.prev = p; } else { l.tail = p; } p.next = move x; n.next = move l.head; n.prev = null; n.next.prev = n; l.head = move n; }"#, r#"let l = four(); touch(l, l.head.next.next); show(l); evict(l); show(l);"#, "0 2 3 1 \n2 3 1 \n"),
        ("before", r#"fn before(l: *L, v: int, w: int) { let c = l.head; while c != null && c.v != v { c = c.next; } if c == null { return; } let p = c.prev; if p == null { front(l, w); return; } let n = new N { v: w, next: move p.next, prev: p }; if n.next != null { n.next.prev = n; } p.next = n; }"#, r#"let l = four(); before(l, 2, 9); evict(l); show(l);"#, "1 2 9 3 \n"),
    ]);
}

#[test]
fn a_tree_with_parents_loses_a_branch() {
    accepted(TREE, &[
        ("prune", r#""#, r#"let t = six(); t.root.r = null; println(depth(find(t, 3)));"#, "3\n"),
        ("leaf", r#"fn drop_leaf(t: *R, k: int) { let c = find(t, k); if c == null || c.l != null || c.r != null { return; } let p = c.up; if p == null { t.root = null; return; } if p.l != null && p.l.k == k { p.l = null; } else { p.r = null; } }"#, r#"let t = six(); drop_leaf(t, 9); println(depth(find(t, 3)));"#, "3\n"),
        ("splice", r#"fn splice(t: *R, k: int) { let c = find(t, k); if c == null || c.r != null { return; } let p = c.up; let s = move c.l; if s != null { s.up = p; } if p == null { t.root = s; } else if p.l != null && p.l.k == k { p.l = s; } else { p.r = s; } }"#, r#"let t = six(); t.root.r.r = null; splice(t, 8); println(depth(find(t, 3)));"#, "3\n"),
        ("rotate", r#"fn rot(t: *R) { let a = move t.root; let b = move a.r; if b == null { t.root = a; return; } a.r = move b.l; if a.r != null { a.r.up = a; } b.up = null; a.up = b; b.l = a; t.root = b; }"#, r#"let t = six(); rot(t); t.root.r = null; println(depth(find(t, 3)));"#, "4\n"),
    ]);
}

#[test]
fn children_in_a_vec_know_their_parent() {
    let source = r#"
import std/vec { Vec, new_vec };
struct E { own tag: str; parent: *E; own kids: *Vec<*E>; }
struct Doc { own root: *E; focus: *E; }
fn e(tag: str) -> *E { return new E { tag: tag, parent: null, kids: new_vec<*E>() }; }
fn attach(p: *E, own k: *E) -> *E { k.parent = p; p.kids.push(k); return p.kids.last(); }
fn path(e: *E) -> str { if e.parent == null { return e.tag.clone(); } return path(e.parent) + "/" + e.tag; }
fn main() {
    let d = new Doc { root: e("html"), focus: null };
    let b = attach(d.root, e("body"));
    d.focus = attach(b, e("p"));
    println(path(d.focus));
    d.focus = null;
    d.root.kids.clear();
    println(d.root.tag, d.root.kids.len);
    let r = e("a");
    let c = attach(r, e("b"));
    println(path(attach(c, e("c"))));
    c.kids.clear();
    println(path(r));
}
"#;
    runs_unowned("within_vec_parent", source, "html/body/p\nhtml 0\na/b/c\na\n");
}
