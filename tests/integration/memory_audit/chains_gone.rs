//! The owner of a chain of nodes loses all of it while a plain pointer into the
//! chain is still used. The nodes trust each other, so the release itself does
//! not tell; often only the caller knows where the pointer leads.

use super::{rejected, runs_unowned};

const HEAD: &str = r#"
import std.vec { Vec, new_vec };
struct N { v: int; own next: *N; }
struct L { own b: *N; at: *N; }
struct D { v: int; own next: *D; prev: *D; }
struct DL { own head: *D; tail: *D; cur: *D; }
struct T { v: int; own l: *T; own r: *T; up: *T; }
struct R { own root: *T; at: *T; }
struct S { own ns: *Vec<*N>; at: *N; }
fn mk(v: int) -> *N { return new N { v: v, next: null }; }
fn ml() -> *L { let l = new L { b: new N { v: 1, next: mk(2) }, at: null }; l.at = l.b; return l; }
fn mt() -> *R { let r = new R { root: new T { v: 1, l: null, r: null, up: null }, at: null }; r.root.l = new T { v: 2, l: null, r: null, up: r.root }; r.at = r.root; return r; }
fn drop(own n: *N) { }
let g: *L = ml();
"#;

fn source(items: &str, body: &str) -> String {
    format!("{HEAD}{items}\nfn main() {{ {body} }}\n")
}

fn refused(cases: &[(&str, &str, &str)]) {
    for (name, items, body) in cases {
        rejected(&format!("chain_{name}"), &source(items, body), "E0406", &[]);
    }
}

fn accepted(cases: &[(&str, &str, &str, &str)]) {
    for (name, items, body, expected) in cases {
        runs_unowned(&format!("chain_{name}"), &source(items, body), expected);
    }
}

#[test]
fn a_pointer_into_a_list_that_is_gone() {
    refused(&[
        ("let_", "fn f(l: *L) { let t = l.at; l.b = mk(9); println(t.v); }", "let l = ml(); f(l);"),
        ("null", "fn f(l: *L) { let t = l.at; l.b = null; println(t.v); }", "let l = ml(); f(l);"),
        ("free", "fn f(l: *L) { let t = l.at; free(l.b); println(t.v); }", "let l = ml(); f(l);"),
        ("field", "fn f(l: *L) { l.b = mk(9); println(l.at.v); }", "let l = ml(); f(l);"),
        ("field_caller", "fn f(l: *L) { l.b = mk(9); }", "let l = ml(); f(l); println(l.at.v);"),
        ("callee_let", "fn c(l: *L) { l.b = null; }\nfn f(l: *L) { let t = l.at; c(l); println(t.v); }", "let l = ml(); f(l);"),
        ("local", "", "let l = ml(); let t = l.at; l.b = mk(9); println(t.v);"),
        ("local_callee", "fn c(l: *L) { l.b = mk(9); }", "let l = ml(); let t = l.at; c(l); println(t.v);"),
        ("arg", "fn f(l: *L, t: *N) { l.b = mk(9); println(t.v); }", "let l = ml(); f(l, l.at);"),
        ("arg2", "fn f(l: *L, t: *N) { l.b = mk(9); println(t.v); }\nfn h(l: *L) { f(l, l.at); }", "let l = ml(); h(l);"),
        ("move_", "fn f(l: *L) { let t = l.at; { let x = move l.b; } println(t.v); }", "let l = ml(); f(l);"),
        ("move_free", "fn f(l: *L) { let t = l.at; let x = move l.b; free(x); println(t.v); }", "let l = ml(); f(l);"),
        ("move_drop", "fn f(l: *L) { let t = l.at; drop(move l.b); println(t.v); }", "let l = ml(); f(l);"),
        ("method", "impl L { fn f(self) { let t = self.at; self.b = null; println(t.v); } }", "let l = ml(); l.f();"),
        ("branch", "fn f(l: *L, x: int) { let t = l.at; if x > 0 { l.b = null; } println(t.v); }", "let l = ml(); f(l, 1);"),
        ("loop", "fn f(l: *L) { let t = l.at; for i in 0..2 { println(t.v); l.b = mk(i); } }", "let l = ml(); f(l);"),
        ("ret", "fn at(l: *L) -> *N { return l.at; }\nfn f(l: *L) { let t = at(l); l.b = null; println(t.v); }", "let l = ml(); f(l);"),
        ("own_let", "fn f(l: *L) { let t = l.b; l.b = null; println(t.v); }", "let l = ml(); f(l);"),
        ("own_next", "fn f(l: *L) { let t = l.b.next; l.b = null; println(t.v); }", "let l = ml(); f(l);"),
        ("walk", "fn f(l: *L) { let t = l.at; t = t.next; l.b = null; println(t.v); }", "let l = ml(); f(l);"),
        ("stored", "fn f(l: *L, t: *N) { l.at = t; l.b = null; }", "let l = ml(); f(l, l.b.next); println(l.at.v);"),
        ("stored2", "fn f(l: *L, t: *N) { l.b = null; l.at = t; }", "let l = ml(); f(l, l.b.next); println(l.at.v);"),
        ("returned", "fn f(l: *L) -> *N { let t = l.at; l.b = null; return t; }", "let l = ml(); let x = f(l); println(x.v);"),
        ("twice", "fn c(l: *L) { l.b = null; }\nfn d(l: *L) { c(l); }\nfn f(l: *L) { let t = l.at; d(l); println(t.v); }", "let l = ml(); f(l);"),
    ]);
}

#[test]
fn the_owner_is_known_by_another_way() {
    refused(&[
        ("module", "", "let t = g.at; g.b = mk(9); println(t.v);"),
        ("module2", "fn c() { g.b = mk(9); }", "let t = g.at; c(); println(t.v);"),
        ("module3", "fn f() { let t = g.at; g.b = mk(9); println(t.v); }", "f();"),
        ("closure", "fn f(l: *L) { let t = l.at; let c = fn() { l.b = null; }; c(); println(t.v); }", "let l = ml(); f(l);"),
        ("other_obj", "struct C { at: *N; }\nfn f(l: *L, c: *C) { l.b = null; println(c.at.v); }", "let l = ml(); let c = new C { at: l.b }; f(l, c);"),
        ("other_let", "struct C { at: *N; }\nfn f(l: *L, c: *C) { let t = c.at; l.b = null; println(t.v); }", "let l = ml(); let c = new C { at: l.b }; f(l, c);"),
        ("joined", "", "let a = ml(); let b = ml(); let x = a; if b.b.v == 1 { x = b; } x.b = null; println(b.at.v);"),
        ("joined_let", "", "let a = ml(); let b = ml(); let x = a; if b.b.v == 1 { x = b; } let t = b.at; x.b = null; println(t.v);"),
        ("joined_call", "fn c(l: *L) { l.b = null; }", "let a = ml(); let b = ml(); let x = a; if b.b.v == 1 { x = b; } c(x); println(b.at.v);"),
        ("via", "struct Q { l: *L; }\nfn c(q: *Q) { q.l.b = null; }\nfn f(l: *L, q: *Q) { let t = l.at; c(q); println(t.v); }", "let l = ml(); let q = new Q { l: l }; f(l, q);"),
        ("via2", "struct Q { l: *L; }\nfn f(l: *L, q: *Q) { let t = l.at; q.l.b = null; println(t.v); }", "let l = ml(); let q = new Q { l: l }; f(l, q);"),
        ("via3", "struct Q { l: *L; }\nfn c(q: *Q) { q.l.b = null; }", "let l = ml(); let q = new Q { l: l }; c(q); println(l.at.v);"),
        ("via4", "struct Q { l: *L; }\nfn n(l: *L) { l.b = null; }\nfn c(q: *Q) { n(q.l); }", "let l = ml(); let q = new Q { l: l }; let t = l.at; c(q); println(l.at.v);"),
        ("reset_other", "struct Q { l: *L; m: *L; }\nfn c(q: *Q) { q.l.b = null; q.m.at = null; }", "let l = ml(); let m = ml(); let q = new Q { l: l, m: m }; c(q); println(l.at.v);"),
        ("reset_moved", "struct Q { l: *L; m: *L; }\nfn c(q: *Q) { q.l.b = null; q.l = q.m; q.l.at = null; }", "let l = ml(); let m = ml(); let q = new Q { l: l, m: m }; c(q); println(l.at.v);"),
        ("reset_early", "struct Q { l: *L; m: *L; }\nfn c(q: *Q, x: int) { q.l.b = null; if x == 0 { q.l.at = null; } }", "let l = ml(); let q = new Q { l: l, m: null }; c(q, 1); println(l.at.v);"),
        ("closure2", "", "let l = ml(); let c = fn() { l.b = null; }; let t = l.at; c(); println(t.v);"),
        ("closure3", "", "let l = ml(); let c = fn() { l.b = null; }; c(); println(l.at.v);"),
        ("module4", "fn c() { g.b = null; }\nfn f() { c(); println(g.at.v); }", "f();"),
    ]);
}

#[test]
fn doubly_linked_lists_trees_and_containers() {
    refused(&[
        ("tail", "fn f(l: *DL) { let t = l.tail; l.head = null; println(t.v); }", "let l = new DL { head: new D { v: 1, next: null, prev: null }, tail: null, cur: null }; l.tail = l.head; f(l);"),
        ("prev", "fn f(l: *DL) { let t = l.tail.prev; l.head = null; println(t.v); }", "let l = new DL { head: new D { v: 1, next: null, prev: null }, tail: null, cur: null }; l.head.next = new D { v: 2, next: null, prev: l.head }; l.tail = l.head.next; f(l);"),
        ("tail_chain", "fn f(l: *DL) { let t = l.tail; l.head.next = null; println(t.v); }", "let l = new DL { head: new D { v: 1, next: null, prev: null }, tail: null, cur: null }; l.head.next = new D { v: 2, next: null, prev: l.head }; l.tail = l.head.next; f(l);"),
        ("tree", "fn f(r: *R) { let t = r.at; r.root = null; println(t.v); }", "let r = mt(); f(r);"),
        ("tree_up", "fn f(r: *R) { let t = r.root.l.up; r.root = null; println(t.v); }", "let r = mt(); f(r);"),
        ("tree_sub", "fn f(r: *R) { let t = r.at; r.root.l = null; println(t.v); }", "let r = mt(); r.at = r.root.l; f(r);"),
        ("vec_clear", "fn f(s: *S) { let t = s.at; s.ns.clear(); println(t.v); }", "let s = new S { ns: new_vec<*N>(), at: null }; s.ns.push(mk(1)); s.at = s.ns[0]; f(s);"),
        ("vec_local", "", "let s = new S { ns: new_vec<*N>(), at: null }; s.ns.push(mk(1)); s.at = s.ns[0]; let t = s.at; s.ns.clear(); println(t.v);"),
        ("clear", "impl DL { fn clear(self) { self.head = null; self.tail = null; } }\nfn f(l: *DL) { let t = l.tail; l.clear(); println(t.v); }", "let l = new DL { head: new D { v: 1, next: null, prev: null }, tail: null, cur: null }; l.tail = l.head; f(l);"),
        ("two", "fn f(l: *DL) { let t = l.cur; l.head = null; l.tail = null; l.cur = null; println(t.v); }", "let l = new DL { head: new D { v: 1, next: null, prev: null }, tail: null, cur: null }; l.cur = l.head; f(l);"),
    ]);
}

#[test]
fn ordinary_list_code_is_valid() {
    accepted(&[
        ("walk", "fn f(l: *L) { let t = l.b; while t != null { print(t.v); t = t.next; } println(\"\"); }", "let l = ml(); f(l);", "12\n"),
        ("insert", "fn f(l: *L) { let t = l.b; let n = mk(5); n.next = move t.next; t.next = move n; println(t.next.next.v); }", "let l = ml(); f(l);", "2\n"),
        ("push", "impl L { fn push(self, v: int) { let n = mk(v); n.next = move self.b; self.b = move n; } }", "let l = ml(); l.push(7); println(l.b.v, l.at.v);", "7 1\n"),
        ("push_let", "impl L { fn push(self, v: int) { let t = self.at; let n = mk(v); n.next = move self.b; self.b = move n; println(t.v); } }", "let l = ml(); l.push(7);", "1\n"),
        ("push_lit", "impl L { fn push(self, v: int) { let t = self.at; self.b = new N { v: v, next: move self.b }; println(t.v); } }", "let l = ml(); l.push(7);", "1\n"),
        ("remove", "impl L { fn rm(self, v: int) { let at = self.b; while at != null && at.next != null { if at.next.v == v { let gone = move at.next; at.next = move gone.next; } else { at = at.next; } } } }", "let l = ml(); l.rm(2); println(l.b.next == null);", "true\n"),
        ("reverse", "impl L { fn rev(self) { let out: *N = null; while self.b != null { let n = move self.b; self.b = move n.next; n.next = move out; out = move n; } self.b = move out; } }", "let l = ml(); l.rev(); println(l.b.v, l.at.v);", "2 1\n"),
        ("dpush", "impl DL { fn push(self, v: int) { let old = self.tail; let n = new D { v: v, next: null, prev: old }; if old == null { self.head = move n; self.tail = self.head; } else { old.next = move n; self.tail = old.next; } } }", "let l = new DL { head: null, tail: null, cur: null }; l.push(1); l.push(2); l.push(3); println(l.tail.prev.v);", "2\n"),
        ("dpop", "impl DL { fn push(self, v: int) { let old = self.tail; let n = new D { v: v, next: null, prev: old }; if old == null { self.head = move n; self.tail = self.head; } else { old.next = move n; self.tail = old.next; } }\nfn pop(self) { let p = self.tail.prev; if p == null { self.head = null; } else { p.next = null; } self.tail = p; } }", "let l = new DL { head: null, tail: null, cur: null }; l.push(1); l.push(2); l.pop(); println(l.tail.v);", "1\n"),
        ("dremove", "impl DL { fn push(self, v: int) { let old = self.tail; let n = new D { v: v, next: null, prev: old }; if old == null { self.head = move n; self.tail = self.head; } else { old.next = move n; self.tail = old.next; } }\nfn rm(self, n: *D) { let p = n.prev; let x = n.next; if x != null { x.prev = p; } else { self.tail = p; } if p == null { let gone = move self.head; self.head = move gone.next; } else { let gone = move p.next; p.next = move gone.next; } } }", "let l = new DL { head: null, tail: null, cur: null }; l.push(1); l.push(2); l.push(3); l.rm(l.head.next); println(l.head.next.v, l.tail.prev.v);", "3 1\n"),
        ("popfront", "impl L { fn pop(self) -> int { let n = move self.b; self.b = move n.next; self.at = self.b; return n.v; } }", "let l = ml(); println(l.pop()); println(l.at.v);", "1\n2\n"),
        ("tree_ins", "fn ins(r: *R, v: int) { if r.root == null { r.root = new T { v: v, l: null, r: null, up: null }; return; } let at = r.root; while true { if v < at.v { if at.l == null { at.l = new T { v: v, l: null, r: null, up: at }; return; } at = at.l; } else { if at.r == null { at.r = new T { v: v, l: null, r: null, up: at }; return; } at = at.r; } } }", "let r = mt(); ins(r, 5); ins(r, 0); println(r.root.r.up.v);", "1\n"),
        ("tail_app", "fn f(l: *L) { let t = l.at; while t.next != null { t = t.next; } t.next = mk(3); println(t.next.v, t.v); }", "let l = ml(); f(l);", "3 2\n"),
    ]);
}

#[test]
fn pointers_that_are_reset_or_not_used_are_valid() {
    accepted(&[
        ("qreset", "struct Q { l: *L; }\nfn c(q: *Q) { q.l.b = null; q.l.at = null; }", "let l = ml(); let q = new Q { l: l }; c(q); println(l.at == null);", "true\n"),
        ("qorder", "struct Q { l: *L; }\nfn c(q: *Q) { q.l.at = null; q.l.b = null; }", "let l = ml(); let q = new Q { l: l }; c(q); println(l.at == null);", "true\n"),
        ("qhelp", "struct Q { l: *L; }\nfn n(l: *L) { l.b = null; l.at = null; }\nfn c(q: *Q) { n(q.l); }", "let l = ml(); let q = new Q { l: l }; c(q); println(l.at == null);", "true\n"),
        ("qbranch", "struct Q { l: *L; }\nfn c(q: *Q, x: int) { if x > 0 { q.l.b = null; q.l.at = null; } }", "let l = ml(); let q = new Q { l: l }; c(q, 1); println(l.at == null);", "true\n"),
        ("other", "fn f(l: *L, m: *L) { let t = l.at; m.b = null; println(t.v); }", "let l = ml(); let m = ml(); f(l, m);", "1\n"),
        ("closure", "", "let l = ml(); let c = fn() { l.b = null; l.at = null; }; c(); println(l.at == null);", "true\n"),
        ("clear", "impl DL { fn clear(self) { self.head = null; self.tail = null; self.cur = null; } }", "let l = new DL { head: new D { v: 1, next: null, prev: null }, tail: null, cur: null }; l.tail = l.head; l.clear(); l.head = new D { v: 4, next: null, prev: null }; l.tail = l.head; println(l.tail.v);", "4\n"),
        ("early", "fn f(l: *L) { let t = l.at; println(t.v); l.b = null; l.at = null; }", "let l = ml(); f(l);", "1\n"),
        ("reset", "fn f(l: *L) { let t = l.at; l.b = mk(9); l.at = l.b; t = l.at; println(t.v); }", "let l = ml(); f(l);", "9\n"),
        ("empty", "fn f(l: *L) { let t = l.at; if l.b == null { l.b = mk(3); } println(t.v); }", "let l = ml(); f(l);", "1\n"),
    ]);
}
