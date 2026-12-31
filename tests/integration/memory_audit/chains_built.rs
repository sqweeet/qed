//! Lists and trees that functions build and change: a constructor sets
//! `parent`, a method takes the head out and puts it back, a new node points at
//! one beside it.

use super::{rejected, runs_unowned};

const LIST: &str = r#"
struct N { v: int; own next: *N; o: *N; }
struct L { own head: *N; }
fn n(v: int) -> *N { return new N { v: v, next: null, o: null }; }
fn mk() -> *L { let l = new L { head: n(1) }; l.head.next = n(2); l.head.next.next = n(3); return l; }
"#;

const TREE: &str = r#"
struct T { v: int; own a: *T; own b: *T; up: *T; }
struct H { own root: *T; at: *T; }
fn t(v: int, up: *T) -> *T { return new T { v: v, a: null, b: null, up: up }; }
fn two() -> *H { let h = new H { root: t(1, null), at: null }; h.root.a = t(2, h.root); h.root.b = t(3, h.root); return h; }
"#;

/// A node with two children that get their parent.
const JOIN: &str = "fn join(v: int, own a: *T, own b: *T) -> *T { let n = new T { v: v, a: move a, b: move b, up: null }; if n.a != null { n.a.up = n; } if n.b != null { n.b.up = n; } return n; }";

fn refused(head: &str, cases: &[(&str, &str, &str)]) {
    for (name, items, body) in cases {
        rejected(&format!("built_{name}"), &format!("{head}{items}\nfn main() {{ {body} }}\n"), "E0406", &[]);
    }
}

fn accepted(head: &str, cases: &[(&str, &str, &str, &str)]) {
    for (name, items, body, expected) in cases {
        runs_unowned(&format!("built_{name}"), &format!("{head}{items}\nfn main() {{ {body} }}\n"), expected);
    }
}

#[test]
fn a_tree_is_built_from_the_leaves() {
    accepted(TREE, &[
        ("join", JOIN, r#"let h = new H { root: join(1, join(2, null, null), join(3, join(4, null, null), null)), at: null }; h.root.b.a = null; println(h.root.b.up.v);"#, "1\n"),
        ("set_again", JOIN, r#"let h = new H { root: join(1, t(2, null), join(3, t(4, null), null)), at: null }; h.root.b.a = null; h.root.b.up = h.root; println(h.root.b.up.v);"#, "1\n"),
        ("sure", "fn join(v: int, own a: *T, own b: *T) -> *T { let n = new T { v: v, a: move a, b: move b, up: null }; n.a.up = n; n.b.up = n; return n; }", r#"let h = new H { root: join(1, t(2, null), join(3, t(4, null), t(5, null))), at: null }; h.root.b.a = null; println(h.root.b.up.v, h.root.b.b.up.v);"#, "1 3\n"),
        ("set_first", "fn join(v: int, own a: *T, own b: *T) -> *T { let n = t(v, null); a.up = n; b.up = n; n.a = move a; n.b = move b; return n; }", r#"let h = new H { root: join(1, t(2, null), join(3, t(4, null), t(5, null))), at: null }; h.root.b.a = null; println(h.root.b.up.v);"#, "1\n"),
        ("method", "impl T { fn set_a(self, own c: *T) { self.a = move c; self.a.up = self; } }", r#"let h = new H { root: t(1, null), at: null }; let s = t(2, null); s.set_a(t(3, null)); h.root.set_a(move s); h.root.a.a = null; println(h.root.a.up.v);"#, "1\n"),
        ("recursive", "fn mk(d: int, up: *T) -> *T { if d == 0 { return null; } let n = t(d, up); n.a = mk(d - 1, n); n.b = mk(d - 1, n); return n; }", r#"let h = new H { root: mk(3, null), at: null }; h.root.a.a = null; println(h.root.a.up.v, h.root.a.b.up.v);"#, "3 2\n"),
        ("fix", "fn fix(c: *T, up: *T) { if c == null { return; } c.up = up; fix(c.a, c); fix(c.b, c); }", r#"let h = new H { root: t(1, null), at: null }; h.root.a = t(2, null); h.root.a.a = t(3, null); fix(h.root, null); h.root.a.a = null; println(h.root.a.up.v);"#, "1\n"),
        ("cursor", "", r#"let h = new H { root: t(1, null), at: null }; h.at = h.root; h.root.a = t(2, h.at); h.root.b = null; println(h.root.a.up.v);"#, "1\n"),
        ("first_child", "fn add(p: *T, v: int) { let n = new T { v: v, a: null, b: move p.a, up: p }; p.a = n; }", r#"let h = new H { root: t(1, null), at: null }; add(h.root, 2); add(h.root, 3); add(h.root.a, 4); h.root.a.a = null; println(h.root.a.up.v, h.root.a.b.v);"#, "1 2\n"),
    ]);
}

#[test]
fn a_new_node_points_beside_itself() {
    refused(TREE, &[
        ("literal", "", r#"let h = two(); h.root.a = new T { v: 9, a: null, b: null, up: h.root.b }; h.root.b = null; println(h.root.a.up.v);"#),
        ("function", "", r#"let h = two(); h.root.a = t(9, h.root.b); h.root.b = null; println(h.root.a.up.v);"#),
        ("uncle", "", r#"let h = two(); h.root.a.a = t(9, h.root.b); h.root.b = null; println(h.root.a.a.up.v);"#),
        ("deep", "", r#"let h = two(); let x = t(9, h.root); x.a = t(8, h.root.b); h.root.a = move x; h.root.b = null; println(h.root.a.a.up.v);"#),
        ("two_deep", "fn pair(p: *T, q: *T) -> *T { let x = t(9, p); let y = t(8, q); x.a = move y; return x; }", r#"let h = two(); h.root.a = pair(h.root, h.root.b); h.root.b = null; println(h.root.a.a.up.v);"#),
        ("rows", "fn row(d: int, up: *T, o: *T) -> *T { if d == 0 { return null; } let x = t(d, o); x.a = row(d - 1, x, o); return x; }", r#"let h = two(); h.root.a = row(2, h.root, h.root.b); h.root.b = null; println(h.root.a.a.up.v);"#),
        ("argument", "fn set(c: *T, up: *T) { c.up = up; }", r#"let h = two(); set(h.root.a, h.root); set(h.root.a, h.root.b); h.root.b = null; println(h.root.a.up.v);"#),
        ("turned", "fn set(c: *T, up: *T) { c.up = up; } fn turn(a: *T, b: *T) { set(b, a); }", r#"let h = two(); turn(h.root, h.root.a); turn(h.root.a, h.root); h.root.a = null; println(h.root.up.v);"#),
        ("wrapped", "fn wrap(own a: *T, b: *T) -> *T { return new T { v: 0, a: a, b: null, up: b }; }", r#"let h = two(); let c = h.root.a; h.root = wrap(move h.root, c); h.root.a = null; println(h.root.up.v);"#),
        ("old_cursor", "fn turn(h: *H) { h.at = h.root.b; }", r#"let h = two(); h.at = h.root; turn(h); h.root.a = t(9, h.at); h.at = null; h.root.b = null; println(h.root.a.up.v);"#),
    ]);
}

#[test]
fn a_function_takes_the_head_out_and_puts_it_back() {
    refused(LIST, &[
        ("again", "fn again(l: *L) { let a = move l.head; l.head = move a; }", r#"let l = mk(); l.head.o = l.head.next.next; again(l); l.head.next = null; println(l.head.o.v);"#),
        ("front", "impl L { fn front(self, v: int) { let a = n(v); a.next = move self.head; self.head = a; } }", r#"let l = mk(); l.head.o = l.head.next.next; l.front(0); l.head.next.next = null; println(l.head.next.o.v);"#),
        ("literal_front", "impl L { fn front(self, v: int) { self.head = new N { v: v, next: move self.head, o: null }; } }", r#"let l = mk(); l.head.o = l.head.next.next; l.front(0); l.head.next.next = null; println(l.head.next.o.v);"#),
        ("pop", "impl L { fn pop(self) { let a = move self.head; self.head = move a.next; } }", r#"let l = mk(); l.head.next.o = l.head.next.next; l.pop(); l.head.next = null; println(l.head.o.v);"#),
        ("swap", "fn swap(l: *L) { let a = move l.head; let b = move a.next; a.next = move b.next; b.next = move a; l.head = move b; }", r#"let l = mk(); l.head.next.o = l.head; swap(l); l.head.next = null; println(l.head.o.v);"#),
        ("cut_there", "fn again(l: *L) { let a = move l.head; l.head = move a; } fn cut(l: *L) { l.head.next = null; }", r#"let l = mk(); l.head.o = l.head.next.next; again(l); cut(l); println(l.head.o.v);"#),
        ("one_method", "impl L { fn front(self, v: int) { let a = n(v); a.next = move self.head; self.head = a; } fn all(self) { self.head.o = self.head.next.next; self.front(0); self.head.next.next = null; println(self.head.next.o.v); } }", r#"let l = mk(); l.all();"#),
        ("given", "fn put(l: *L, own a: *N) { l.head = a; }", r#"let l = mk(); let a = n(1); a.next = n(2); a.o = a.next; put(l, move a); l.head.next = null; println(l.head.o.v);"#),
    ]);
    accepted(LIST, &[
        ("again_reset", "fn again(l: *L) { let a = move l.head; l.head = move a; }", r#"let l = mk(); l.head.o = l.head.next; again(l); l.head.next = null; l.head.o = null; println(l.head.v);"#, "1\n"),
        ("front_back", "fn front(l: *L) { let a = n(0); a.next = move l.head; l.head = a; }", r#"let l = mk(); l.head.next.o = l.head; front(l); l.head.next.next.next = null; println(l.head.next.next.o.v);"#, "1\n"),
    ]);
}

#[test]
fn the_message_names_the_store_that_costs_the_back_pointer() {
    let source = r#"
struct N { v: int; own next: *N; prev: *N; }
struct L { own head: *N; }
fn front(l: *L, v: int) {
    let old = move l.head;
    l.head = new N { v: v, next: null, prev: null };
    if old != null { old.prev = l.head; }
    l.head.next = move old;
}
fn main() {
    let l = new L { head: null };
    for i in 0..3 { front(l, i); }
    l.head.next.next = null;
    println(l.head.next.prev.v);
}
"#;
    rejected("built_hint", source, "E0406", &["line 13", "'prev' would stay valid", "the store in line 7"]);
}
