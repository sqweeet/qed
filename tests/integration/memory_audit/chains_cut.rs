//! A node loses the ones behind it while a plain pointer to one of them is
//! still used. Appending, inserting, removing and reversing must stay valid.

use super::{rejected, runs_unowned};

const HEAD: &str = r#"
struct N { v: int; own next: *N; }
struct L { own head: *N; tail: *N; cur: *N; }
struct T { v: int; own l: *T; own r: *T; up: *T; }
struct R { own root: *T; at: *T; }
fn n(v: int) -> *N { return new N { v: v, next: null }; }
fn mk() -> *L { let l = new L { head: n(1), tail: null, cur: null }; l.head.next = n(2); l.head.next.next = n(3); l.tail = l.head.next.next; return l; }
fn t(v: int, up: *T) -> *T { return new T { v: v, l: null, r: null, up: up }; }
fn mt() -> *R { let r = new R { root: t(1, null), at: null }; r.root.l = t(2, r.root); r.root.r = t(3, r.root); r.at = r.root.l; return r; }
let g: *L = mk();
fn waste() { let z = new N { v: 99, next: null }; let y = new T { v: 99, l: null, r: null, up: null }; }
"#;

fn source(items: &str, body: &str) -> String {
    format!("{HEAD}{items}\nfn main() {{ {body} }}\n")
}

fn refused(cases: &[(&str, &str, &str)]) {
    for (name, items, body) in cases {
        rejected(&format!("cut_{name}"), &source(items, body), "E0406", &[]);
    }
}

fn accepted(cases: &[(&str, &str, &str, &str)]) {
    for (name, items, body, expected) in cases {
        runs_unowned(&format!("cut_{name}"), &source(items, body), expected);
    }
}

#[test]
fn a_list_is_cut_in_front_of_its_tail() {
    refused(&[
        ("null", "", "let l = mk(); l.head.next = null; waste(); println(l.tail.v);"),
        ("fresh", "", "let l = mk(); l.head.next = n(9); waste(); println(l.tail.v);"),
        ("deep", "", "let l = mk(); l.head.next.next = null; waste(); println(l.tail.v);"),
        ("free", "", "let l = mk(); free(l.head.next); waste(); println(l.tail.v);"),
        ("walk", "", "let l = mk(); let c = l.head; while c.v != 2 { c = c.next; } c.next = null; waste(); println(l.tail.v);"),
        ("cur2", "", "let l = mk(); l.cur = l.head; l.cur.next = null; waste(); println(l.tail.v);"),
        ("loop", "", "let l = mk(); for i in 0..2 { println(l.tail.v); l.head.next = n(7); }"),
        ("closure", "", "let l = mk(); let c = fn() { l.head.next = null; }; c(); waste(); println(l.tail.v);"),
        ("wrongnull", "", "let l = mk(); if l.head == null { return; } if l.tail.next == null { l.head.next = n(4); } waste(); println(l.tail.v);"),
        ("stale", "", "let l = mk(); let c = l.tail; if c.next == null { c = l.head; c.next = n(4); } waste(); println(l.tail.v);"),
        ("stale2", "", "let l = mk(); let c = l.tail; if c.next == null { c.next = n(4); l.tail = c.next; c.next = n(5); } waste(); println(l.tail.v);"),
        ("other", "struct C { at: *N; }", "let l = mk(); let c = new C { at: l.tail }; l.head.next = null; waste(); println(c.at.v);"),
        ("othercall", "struct C { at: *N; } fn f(l: *L, c: *C) { l.head.next = null; waste(); println(c.at.v); }", "let l = mk(); let c = new C { at: l.tail }; f(l, c);"),
    ]);
}

#[test]
fn a_callee_cuts_the_list() {
    refused(&[
        ("call", "fn cut(l: *L) { l.head.next = null; }", "let l = mk(); cut(l); waste(); println(l.tail.v);"),
        ("call2", "fn cut(l: *L) { l.head.next = null; } fn c2(l: *L) { cut(l); }", "let l = mk(); c2(l); waste(); println(l.tail.v);"),
        ("callfresh", "fn cut(l: *L) { l.head.next = n(9); }", "let l = mk(); cut(l); waste(); println(l.tail.v);"),
        ("node", "fn cut(x: *N) { x.next = null; }", "let l = mk(); cut(l.head); waste(); println(l.tail.v);"),
        ("node2", "fn cut(x: *N) { x.next.next = null; }", "let l = mk(); cut(l.head); waste(); println(l.tail.v);"),
        ("node3", "fn cut(x: *N) { let c = x; while c.next.next != null { c = c.next; } c.next = null; }", "let l = mk(); cut(l.head); waste(); println(l.tail.v);"),
        ("inner", "fn f(l: *L) { l.head.next = null; waste(); println(l.tail.v); }", "let l = mk(); f(l);"),
        ("innerlet", "fn f(l: *L) { let x = l.tail; l.head.next = null; waste(); println(x.v); }", "let l = mk(); f(l);"),
        ("walkcall", "fn cut(l: *L, v: int) { let c = l.head; while c.v != v { c = c.next; } c.next = null; }", "let l = mk(); cut(l, 2); waste(); println(l.tail.v);"),
        ("cur", "fn cut(l: *L) { l.cur.next = null; }", "let l = mk(); l.cur = l.head; cut(l); waste(); println(l.tail.v);"),
        ("curin", "fn f(l: *L) { l.cur.next = null; waste(); println(l.tail.v); }", "let l = mk(); l.cur = l.head; f(l);"),
        ("curlet", "fn f(l: *L) { let c = l.cur; c.next = n(5); waste(); println(l.tail.v); }", "let l = mk(); l.cur = l.head; f(l);"),
        ("branch", "fn cut(l: *L, k: int) { if k > 1 { l.head.next = null; } }", "let l = mk(); cut(l, 2); waste(); println(l.tail.v);"),
        ("module", "fn cut() { g.head.next = null; }", "cut(); waste(); println(g.tail.v);"),
        ("method", "impl L { fn cut(self) { self.head.next = null; } }", "let l = mk(); l.cut(); waste(); println(l.tail.v);"),
        ("stale3", "fn app(l: *L) { l.cur.next = n(6); }", "let l = mk(); l.cur = l.tail; if l.cur.next == null { app(l); l.tail = l.cur.next; l.cur.next = n(8); } waste(); println(l.tail.v);"),
        ("afterins", "fn ins(l: *L) { l.head.next = new N { v: 7, next: move l.head.next }; }", "let l = mk(); ins(l); l.head.next = null; waste(); println(l.tail.v);"),
        ("afterins2", "fn ins(l: *L) { l.head.next = new N { v: 7, next: move l.head.next }; }", "let l = mk(); ins(l); l.head = null; waste(); println(l.tail.v);"),
        ("afterrm", "fn rm(l: *L) { let d = move l.head.next; l.head.next = move d.next; }", "let l = mk(); rm(l); l.head = null; waste(); println(l.tail.v);"),
    ]);
}

#[test]
fn a_branch_of_a_tree_is_cut() {
    refused(&[
        ("tree", "", "let r = mt(); r.root.l = null; waste(); println(r.at.v);"),
        ("treecall", "fn c(r: *R) { r.root.l = null; }", "let r = mt(); c(r); waste(); println(r.at.v);"),
        ("treeup", "fn c(x: *T) { x.up.l = null; }", "let r = mt(); c(r.at); waste(); println(r.at.v);"),
        ("treewalk", "fn c(r: *R, v: int) { let x = r.root; while x.l != null && x.l.v != v { x = x.l; } x.l = null; }", "let r = mt(); c(r, 2); waste(); println(r.at.v);"),
    ]);
}

#[test]
fn list_code_that_cuts_nothing_in_use_is_valid() {
    accepted(&[
        ("keep", "", "let l = mk(); l.cur = l.head; l.cur.next = null; println(l.cur.v);", "1\n"),
        ("keepcall", "fn cut(l: *L) { l.cur.next = null; }", "let l = mk(); l.cur = l.head; cut(l); println(l.cur.v);", "1\n"),
        ("keepin", "fn f(l: *L) { l.cur.next = null; println(l.cur.v); }", "let l = mk(); l.cur = l.head; f(l);", "1\n"),
        ("self", "fn f(l: *L) { let c = l.head; c.next = null; println(c.v); }", "let l = mk(); f(l);", "1\n"),
        ("reset", "fn cut(l: *L) { l.head.next = null; l.tail = l.head; }", "let l = mk(); cut(l); println(l.tail.v);", "1\n"),
        ("resetlater", "fn cut(l: *L) { l.head.next = null; }", "let l = mk(); cut(l); l.tail = l.head; println(l.tail.v);", "1\n"),
        ("push", "fn push(l: *L, v: int) { if l.tail == null { l.head = n(v); l.tail = l.head; return; } l.tail.next = n(v); l.tail = l.tail.next; }", "let l = new L { head: null, tail: null, cur: null }; for i in 0..4 { push(l, i); } println(l.tail.v, l.head.v);", "3 0\n"),
        ("pushlet", "fn push(l: *L, v: int) { let old = l.tail; if old == null { l.head = n(v); l.tail = l.head; } else { old.next = n(v); l.tail = old.next; } }", "let l = mk(); push(l, 8); println(l.tail.v, l.head.v);", "8 1\n"),
        ("pushcur", "fn push(l: *L, v: int) { if l.tail.next == null { l.tail.next = n(v); l.tail = l.tail.next; } }", "let l = mk(); l.cur = l.head.next; push(l, 8); println(l.tail.v, l.cur.v);", "8 2\n"),
        ("appendwalk", "fn app(l: *L, v: int) { let c = l.head; while c.next != null { c = c.next; } c.next = n(v); }", "let l = mk(); app(l, 8); println(l.tail.v, l.tail.next.v);", "3 8\n"),
        ("remove", "fn rm(l: *L, v: int) { let c = l.head; while c.next != null { if c.next.v == v { let d = move c.next; c.next = move d.next; } else { c = c.next; } } }", "let l = mk(); rm(l, 2); println(l.head.next.v, l.tail.v);", "3 3\n"),
        ("remove1", "fn rm(l: *L, v: int) { let c = l.head; while c.next.v != v { c = c.next; } let d = move c.next; c.next = move d.next; }", "let l = mk(); l.cur = l.head; rm(l, 2); println(l.cur.v, l.tail.v);", "1 3\n"),
        ("insert", "fn ins(l: *L, v: int) { let c = l.head; let x = n(v); x.next = move c.next; c.next = move x; }", "let l = mk(); ins(l, 7); println(l.head.next.v, l.tail.v);", "7 3\n"),
        ("inscur", "fn ins(l: *L, v: int) { let c = l.cur; let x = n(v); x.next = move c.next; c.next = move x; }", "let l = mk(); l.cur = l.head; ins(l, 7); println(l.cur.next.v, l.tail.v);", "7 3\n"),
        ("rmcur", "fn rm(l: *L) { let d = move l.cur.next; l.cur.next = move d.next; }", "let l = mk(); l.cur = l.head; rm(l); println(l.cur.next.v, l.tail.v);", "3 3\n"),
        ("popfront", "fn pop(l: *L) -> int { let d = move l.head; l.head = move d.next; return d.v; }", "let l = mk(); println(pop(l), l.tail.v);", "1 3\n"),
        ("reverse", "fn rev(l: *L) { let out: *N = null; while l.head != null { let x = move l.head; l.head = move x.next; x.next = move out; out = move x; } l.head = move out; }", "let l = mk(); rev(l); println(l.head.v, l.tail.v);", "3 3\n"),
        ("split", "fn cut(l: *L) -> *N { return move l.head.next; }", "let l = mk(); let rest = cut(l); println(l.tail.v, rest.v);", "3 2\n"),
        ("splitlet", "", "let l = mk(); let rest = move l.head.next; l.head.next = null; println(l.tail.v, rest.v);", "3 2\n"),
        ("two", "fn cut(l: *L) { l.head.next = null; }", "let l = mk(); let m = mk(); cut(l); println(m.tail.v);", "3\n"),
    ]);
}

#[test]
fn tree_code_is_valid() {
    accepted(&[
        ("tree", "fn ins(r: *R, v: int) { let c = r.root; while true { if v < c.v { if c.l == null { c.l = t(v, c); return; } c = c.l; } else { if c.r == null { c.r = t(v, c); return; } c = c.r; } } }", "let r = mt(); ins(r, 9); ins(r, 0); println(r.at.v, r.at.l.up.v);", "2 2\n"),
        ("treeup", "fn depth(x: *T) -> int { let d = 0; let c = x; while c.up != null { c = c.up; d = d + 1; } return d; }", "let r = mt(); println(depth(r.at));", "1\n"),
        ("treeprune", "", "let r = mt(); r.at = null; r.root.l = null; println(r.root.r.up.v);", "1\n"),
        ("treenew", "", "let r = new R { root: t(1, null), at: null }; r.at = r.root; if r.root.l == null { r.root.l = t(2, r.at); } println(r.at.v, r.root.l.up.v);", "1 1\n"),
    ]);
}
