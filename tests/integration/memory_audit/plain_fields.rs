//! Borrows in plain fields: of the object itself, through calls, and in parts
//! that move to another owner.

use super::super::{compile_and_run, temp_test_dir, TestDir};
use super::{rejected, runs};
use qed::BuildOptions;

const HEAD: &str = r#"
import std/vec { Vec, new_vec };
struct Box { own name: str; own child: *Box; peer: *Box; tag: str; }
struct View { s: str; b: *Box; }
struct Deep { v: View; n: int; }
fn mk(n: int) -> *Box { return new Box { name: f"b{n}", child: null, peer: null, tag: "t" }; }
fn link(a: *Box, b: *Box) { a.peer = b; }
fn note(a: *Box, t: str) { a.tag = t; }
"#;

fn bad(name: &str, body: &str, parts: &[&str]) {
    rejected(name, &format!("{HEAD}{body}"), "E0406", parts);
}

fn good(name: &str, body: &str, expected: &str) {
    runs(name, &format!("{HEAD}{body}"), expected);
}

#[test]
fn objects_that_borrow_from_themselves() {
    bad(
        "tag_is_own_name",
        r#"fn main() { let a = mk(1); a.tag = a.name; a.name = "z"; println(a.tag); }"#,
        &["the value stored here points to freed memory", "'a'"],
    );
    bad(
        "current_line",
        r#"struct Ed { own lines: *Vec<*Box>; cur: *Box; }
         impl Ed { fn pick(self) { if self.lines.len > 0 { self.cur = self.lines.get(0); } } fn wipe(self) { self.lines.clear(); } fn show(self) { println(self.cur.name); } }
         fn main() { let e = new Ed { lines: new_vec<*Box>(), cur: null }; e.lines.push(mk(1)); e.pick(); e.wipe(); e.show(); }"#,
        &["a value stored in 'e' points to freed memory"],
    );
    bad(
        "after_a_move",
        r#"fn main() { let a = mk(1); a.tag = a.name; let b = move a; b.name = "zz"; println(b.tag); }"#,
        &["points to freed memory", "'b'"],
    );
    bad(
        "part_borrows_from_the_whole",
        r#"fn main() { let a = mk(1); a.child = mk(2); a.child.tag = a.name; a.name = "zz"; println(a.child.tag); }"#,
        &["points to freed memory", "'a'"],
    );
    bad(
        "returned_with_its_borrow",
        r#"fn made() -> *Box { let a = mk(1); a.tag = a.name; return a; }
         fn main() { let a = made(); println(a.tag); a.name = "z"; println(a.tag); }"#,
        &["points to freed memory", "'a'"],
    );
    good(
        "field_is_set_again",
        r#"struct Ed { own lines: *Vec<*Box>; cur: *Box; }
         impl Ed {
             fn pick(self, i: int) { if i >= 0 && i < self.lines.len { self.cur = self.lines.get(i); } else { self.cur = null; } }
             fn drop_last(self) { if self.lines.len > 0 { self.lines.pop(); } self.pick(0); }
             fn show(self) { if self.cur != null { println(self.cur.name); } else { println("-"); } }
         }
         fn main() { let e = new Ed { lines: new_vec<*Box>(), cur: null }; for i in 0..2 { e.lines.push(mk(i)); } e.pick(1); e.show(); e.drop_last(); e.show(); e.drop_last(); e.show(); }"#,
        "b1\nb0\n-\n",
    );
    good(
        "whole_part_is_replaced",
        r#"struct Pane { line: *Box; n: int; }
         struct Ed { own lines: *Vec<*Box>; own pane: *Pane; }
         impl Ed { fn load(self, n: int) { self.pane = null; self.lines.clear(); for i in 0..n { self.lines.push(mk(i)); } let p = new Pane { line: null, n: n }; if self.lines.len > 0 { p.line = self.lines.get(0); } self.pane = p; } }
         fn main() { let e = new Ed { lines: new_vec<*Box>(), pane: null }; e.load(2); println(e.pane.line.name); e.load(3); println(e.pane.line.name, e.pane.n); }"#,
        "b0\nb0 3\n",
    );
}

#[test]
fn plain_pointers_through_calls() {
    bad(
        "result_from_behind_a_peer",
        r#"fn f(a: *Box) -> str { return a.peer.name; }
         fn main() { let a = mk(1); let b = mk(2); link(a, b); let p = f(a); b.name = "z"; println(p); }"#,
        &["'p' points to freed memory", "'b'"],
    );
    bad(
        "changed_behind_a_peer",
        r#"fn main() { let a = mk(1); let b = mk(2); link(a, b); let p = a.peer; let q = p.name; p.name = "z"; println(q); }"#,
        &["'q' points to freed memory"],
    );
    bad(
        "two_steps",
        r#"fn f(a: *Box) { a.peer.peer.name = "z"; }
         fn main() { let a = mk(1); let b = mk(2); let c = mk(3); link(a, b); link(b, c); let p = c.name; f(a); println(p); }"#,
        &["'p' points to freed memory", "'c'"],
    );
    bad(
        "value_struct_result",
        r#"fn f(d: Deep) -> str { return d.v.s; }
         fn main() { let b = mk(2); let p = f(Deep { v: View { s: b.name, b: null }, n: 1 }); b.name = "z"; println(p); }"#,
        &["'p' points to freed memory", "'b'"],
    );
    bad(
        "stored_behind_a_peer",
        r#"fn f(a: *Box, c: *Box) { a.peer.tag = c.name; }
         fn main() { let a = mk(1); let b = mk(2); link(a, b); { let c = mk(3); f(a, c); } println(b.tag); }"#,
        &["points to freed memory", "'c' went out of scope"],
    );
    bad(
        "freed_through_a_local",
        r#"fn f(a: *Box) { let q = a.peer; free(q); }
         fn main() { let a = mk(1); let b = mk(2); link(a, b); f(a); println(b.name); }"#,
        &["'f' frees or gives away a pointer stored in 'a'", "'b'"],
    );
    bad(
        "swapped_fields",
        r#"fn swap(a: *Box, b: *Box) { let t = a.tag; a.tag = b.tag; b.tag = t; }
         fn main() { let a = mk(1); let b = mk(2); let c = mk(3); note(a, c.name); swap(a, b); c.name = "zz"; println(b.tag); }"#,
        &["points to freed memory", "'c'"],
    );
    good(
        "callee_replaces_a_dead_field",
        r#"fn wipe(a: *Box, n: int) { if n <= 0 { a.peer = null; return; } wipe(a, n - 1); }
         fn main() { let a = mk(1); { let b = mk(2); link(a, b); println(a.peer.name); } let c = mk(3); link(a, c); println(a.peer.name); { let b = mk(4); link(a, b); } wipe(a, 2); println(a.peer == null); }"#,
        "b2\nb3\ntrue\n",
    );
    good(
        "stored_and_read",
        r#"fn f(a: *Box, c: *Box) -> str { a.peer.tag = c.name; return a.peer.tag; }
         fn main() { let c = mk(3); let a = mk(1); let b = mk(2); link(a, b); println(f(a, c), b.tag); a.name = "x"; println(b.tag); }"#,
        "b3 b3\nb3\n",
    );
}

#[test]
fn parts_that_leave_their_owner() {
    bad(
        "popped_with_a_peer",
        r#"fn main() { let v = new_vec<*Box>(); let b = mk(2); let n = mk(1); link(n, b); v.push(n); let x = v.pop(); free(b); println(x.peer.name); }"#,
        &["points to freed memory", "'b' was freed"],
    );
    bad(
        "child_with_a_peer",
        r#"fn main() { let a = mk(1); a.child = mk(2); a.child.tag = a.name; let c = move a.child; a.name = "zz"; println(c.tag); }"#,
        &["points to freed memory", "'a'"],
    );
    bad(
        "popped_from_a_parameter",
        r#"fn f(v: *Vec<*Box>, b: *Box) { if v.len > 0 { let x = v.pop(); b.name = "z"; println(x.tag); } }
         fn main() { let v = new_vec<*Box>(); let b = mk(2); let n = mk(1); note(n, b.name); v.push(n); f(v, b); }"#,
        &["'f' may release 'v'", "'b'"],
    );
}

#[test]
fn deferred_code_changes_the_result() {
    bad(
        "defer_releases_the_result",
        r#"fn f(b: *Box) -> str { defer b.name = "x"; return b.name; }
         fn main() { println(f(mk(1))); }"#,
        &["the returned value points to freed memory", "'b'"],
    );
    good(
        "defer_changes_something_else",
        r#"fn f(b: *Box) -> str { defer b.child = null; return b.name; }
         fn main() { let b = mk(1); b.child = mk(2); println(f(b), b.child == null); }"#,
        "b1 true\n",
    );
}

#[test]
fn arena_objects_do_not_share_fields() {
    bad(
        "second_object_of_an_arena",
        r#"fn main() { let x = mk(1); let y = mk(2); arena { let a = new View { s: "", b: null }; let b = new View { s: "", b: null }; a.s = x.name; b.s = y.name; x.name = "zz"; println(a.s, b.s); } }"#,
        &["points to freed memory", "'x'"],
    );
}

#[test]
fn value_structs_inside_objects() {
    bad(
        "inner_field",
        r#"struct Hold { v: View; n: int; }
         fn main() { let h = new Hold { v: View { s: "", b: null }, n: 1 }; { let x = mk(3); h.v.s = x.name; } println(h.v.s); }"#,
        &["points to freed memory", "'x' went out of scope"],
    );
    good(
        "inner_field_in_scope",
        r#"struct Hold { d: Deep; n: int; }
         fn main() { let x = mk(3); let h = new Hold { d: Deep { v: View { s: "", b: null }, n: 1 }, n: 1 }; h.d.v.s = x.name; h.d.v.b = x; println(h.d.v.s, h.d.v.b.name); }"#,
        "b3 b3\n",
    );
}

#[test]
fn fields_of_inner_structs_are_separate() {
    let hold = "struct Hold { own name: str; d: Deep; rows: View[]; }
         fn hold() -> *Hold { return new Hold { name: \"h\", d: Deep { v: View { s: \"\", b: null }, n: 1 }, rows: make View[2] }; }
         fn set(h: *Hold, s: str) -> str { h.d.v.s = s; return h.d.v.s; }";
    good(
        "set_again_in_a_loop",
        &format!("{hold}
         fn main() {{ let h = hold(); for i in 0..3 {{ let line = f\"l{{i}}\"; h.d.v.s = line; print(h.d.v.s, set(h, line), \"\"); print(line, \"\"); }} h.d.v.s = \"end\"; println(h.d.v.s); }}"),
        "l0 l0 l0 l1 l1 l1 l2 l2 l2 end\n",
    );
    good(
        "the_other_field_is_alive",
        &format!("{hold}
         fn main() {{ let h = hold(); let x = mk(1); h.d.v = View {{ s: h.name, b: x }}; h.name = \"new\"; println(h.d.v.b.name); h.d.v.s = h.name; println(h.d.v.s, x.name); }}"),
        "b1\nnew b1\n",
    );
    bad(
        "one_field_of_a_new_struct",
        &format!("{hold}
         fn main() {{ let h = hold(); let x = mk(1); h.d.v = View {{ s: x.name, b: x }}; h.d.v.b = null; x.name = \"q\"; println(h.d.v.s); }}"),
        &["points to freed memory", "'x'"],
    );
    bad(
        "copy_of_an_inner_struct",
        &format!("{hold}
         fn main() {{ let h = hold(); h.d.v.s = h.name; let v = h.d.v; h.name = \"q\"; println(v.s); }}"),
        &["'v' points to freed memory", "'h'"],
    );
    bad(
        "element_of_an_owned_slice",
        &format!("{hold}
         fn main() {{ let h = hold(); let x = mk(1); h.rows[1].s = x.name; x.name = \"q\"; println(h.rows[1].s); }}"),
        &["points to freed memory", "'x'"],
    );
}

#[test]
fn an_object_moved_into_a_plain_field_keeps_its_borrows() {
    bad(
        "the_field_beside_it_is_set",
        r#"fn main() { let a = mk(1); let x = mk(2); { let b = mk(3); b.tag = x.name; a.peer = b; } a.tag = "z"; x.name = "q"; println(a.peer.tag); }"#,
        &["points to freed memory", "'x'"],
    );
    bad(
        "in_a_struct_literal",
        r#"fn main() { let x = mk(2); let b = mk(3); b.tag = x.name; let v = View { s: "", b: b }; x.name = "q"; println(v.b.tag); }"#,
        &["points to freed memory", "'x'"],
    );
    bad(
        "in_an_inner_struct",
        r#"struct Hold { v: View; n: int; }
         fn main() { let x = mk(2); let h = new Hold { v: View { s: "", b: null }, n: 1 }; { let b = mk(3); b.tag = x.name; h.v.b = b; } x.name = "q"; println(h.v.b.tag); }"#,
        &["points to freed memory", "'x'"],
    );
    bad(
        "moved_there_by_a_function",
        r#"fn put(a: *Box, x: *Box) { let b = mk(3); b.tag = x.name; a.peer = b; }
         fn main() { let a = mk(1); let x = mk(2); put(a, x); println(a.peer.tag); x.name = "q"; println(a.peer.tag); }"#,
        &["points to freed memory", "'x'"],
    );
    bad(
        "returned_in_a_struct",
        r#"fn made(x: *Box) -> View { let b = mk(3); b.tag = x.name; return View { s: "", b: b }; }
         fn main() { let x = mk(2); let v = made(x); x.name = "q"; println(v.b.tag); }"#,
        &["points to freed memory", "'x'"],
    );
}

#[test]
fn a_handle_in_a_plain_field_is_not_taken_for_a_node() {
    // The tabs are plain nodes, and each term keeps a `ptr` to the album.
    good(
        "handle_beside_nodes",
        r#"struct Album { n: int; }
         struct Term { rows: int; target: ptr; }
         struct Tab { id: int; own term: *Term; next: *Tab; }
         struct App { album: *Album; first: *Tab; }
         fn free_tab(own t: *Tab) { }
         impl App {
             fn open(self, id: int) { let t = new Tab { id: id, term: new Term { rows: 2, target: null }, next: null }; t.term.target = self.album as ptr; t.next = self.first; self.first = t; }
         }
         fn step(a: *App) { a.open(1); a.open(2); let t = a.first; a.first = null; while t != null { let next = t.next; print(t.id, ""); free_tab(t); t = next; } println(a.first == null); }
         fn main() { let s = new Album { n: 7 }; let a = new App { album: s, first: null }; step(a); println(s.n); }"#,
        "2 1 true\n7\n",
    );
}

#[test]
fn nodes_may_be_taken_one_after_another() {
    let list = "struct N { v: int; own next: *N; prev: *N; }
         struct L { own head: *N; tail: *N; }
         fn list(n: int) -> *L { let l = new L { head: null, tail: null }; for i in 0..n { let next = new N { v: i, next: move l.head, prev: null }; l.head = next; if l.head.next != null { l.head.next.prev = l.head; } else { l.tail = l.head; } } return l; }";
    good(
        "two_pops_in_one_function",
        &format!("{list}
         fn drop_two(l: *L) {{ if l.head != null {{ let n = move l.head; l.head = move n.next; }} if l.head != null {{ let n = move l.head; l.head = move n.next; }} if l.head != null {{ l.head.prev = null; }} }}
         fn main() {{ let l = list(5); drop_two(l); println(l.head.v, l.tail.v); }}"),
        "2 0\n",
    );
    good(
        "nodes_change_places",
        &format!("{list}
         fn swap(l: *L) {{ let a = move l.head; if a == null {{ return; }} let b = move a.next; if b == null {{ l.head = a; return; }} a.next = move b.next; b.next = a; l.head = b; }}
         fn spill(from: *L, to: *L) {{ while from.head != null {{ let n = move from.head; from.head = move n.next; n.next = move to.head; to.head = n; }} from.tail = null; }}
         fn main() {{ let l = list(4); swap(l); println(l.head.v, l.head.next.v, l.head.next.next.v); let to = list(1); spill(l, to); println(to.head.v, l.head == null); }}"),
        "2 3 1\n0 true\n",
    );
}

#[test]
fn a_local_stored_in_a_plain_field_and_used_again() {
    good(
        "value_struct_with_a_part",
        r#"fn main() { let x = mk(3); let v = View { s: x.name, b: x }; println(v.s, v.b.name, x.name); }"#,
        "b3 b3 b3\n",
    );
    good(
        "doubly_linked_list",
        r#"struct N { v: int; own next: *N; prev: *N; }
         struct L { own head: *N; tail: *N; }
         impl L {
             fn push_front(self, v: int) { let n = new N { v: v, next: move self.head, prev: null }; if n.next != null { n.next.prev = n; } self.head = n; if self.tail == null { self.tail = self.head; } }
             fn push_back(self, v: int) { if self.tail == null { self.push_front(v); return; } let t = self.tail; t.next = new N { v: v, next: null, prev: t }; self.tail = t.next; }
             fn pop_back(self) -> int { if self.tail == null { return -1; } let v = self.tail.v; let p = self.tail.prev; if p == null { self.head = null; self.tail = null; } else { p.next = null; self.tail = p; } return v; }
         }
         fn main() { let l = new L { head: null, tail: null }; for i in 0..3 { l.push_back(i); l.push_front(-i); } for i in 0..7 { print(l.pop_back(), ""); } println(""); }"#,
        "2 1 0 0 -1 -2 -1 \n",
    );
    bad(
        "stored_and_outlived",
        r#"fn main() { let a = mk(1); { let b = mk(2); a.peer = b; println(b.name); } println(a.peer.name); }"#,
        &["points to freed memory", "'b' went out of scope"],
    );
}

#[test]
fn an_object_stored_in_itself() {
    good(
        "own_peer",
        r#"struct Ring { t: str; next: *Ring; }
         fn ring() -> *Ring { let r = new Ring { t: "one", next: null }; r.next = r; return r; }
         fn main() {
             let a = mk(1); a.peer = a;
             for i in 0..3 { let b = mk(i); b.peer = b; }
             let r = ring(); println(r.next.next.t);
         }"#,
        "one\n",
    );
    // `y` is given to the object that its own field leads to.
    let source = r#"struct Ring { t: str; next: *Ring; }
        fn main() { let x = new Ring { t: "x", next: null }; let y = new Ring { t: "y", next: x }; y.next.next = y; println(x.next.t); }"#;
    let dir = TestDir(temp_test_dir("path_through_itself"));
    std::fs::write(dir.0.join("main.qed"), source).unwrap();
    assert_eq!(compile_and_run(&dir.0, "main.qed", BuildOptions::default()), (0, "y\n".to_string()));
}

#[test]
fn an_object_taken_out_of_a_plain_field_keeps_its_borrows() {
    const OWNER: &str = r#"struct O { own k: *View; }
        struct H { f: *View; }
        fn give(h: *H, o: *O) { o.k = h.f; h.f = null; }
        fn wrap(h: *H) -> *O { let o = new O { k: null }; give(h, o); return o; }
        let kept: *View = null;
        fn keep(h: *H) { kept = h.f; }
        "#;
    const START: &str = r#"let c = mk(1); let v = new View { s: c.name, b: c }; let h = new H { f: v };"#;
    let lost = |name: &str, body: &str, part: &str| bad(name, &format!("{OWNER}fn main() {{ {body} }}"), &[part]);
    let freed = "points to freed memory";
    lost("taken_here", &format!(r#"{START} let o = new O {{ k: null }}; o.k = h.f; c.name = "z"; println(o.k.s);"#), freed);
    lost("taken_literal", &format!(r#"{START} let o = new O {{ k: h.f }}; c.name = "z"; println(o.k.s);"#), freed);
    lost("taken_by_call", &format!(r#"{START} let o = new O {{ k: null }}; give(h, o); c.name = "z"; println(o.k.s);"#), freed);
    lost("taken_and_returned", &format!(r#"{START} let o = wrap(h); c.name = "z"; println(o.k.s);"#), freed);
    lost("taken_scope", &format!(r#"let o = new O {{ k: null }}; {{ {START} o.k = h.f; }} println(o.k.s);"#), freed);
    lost("taken_by_module", &format!(r#"{START} keep(h); c.name = "z"; println(kept.s);"#), "does not live long enough");
    good(
        "taken_alive",
        &format!(r#"{OWNER}fn main() {{ let c = mk(1); let v = new View {{ s: c.name, b: null }}; let h = new H {{ f: v }}; let o = wrap(h); println(o.k.s, h.f == null, c.name); }}"#),
        "b1 true b1\n",
    );
}
