//! Pointers that walk through owned links, and what they may release there.
//!
//! A release through `c.next` frees only what lies below `c`: `c` and a pointer
//! that walked behind it stay valid (`src/memory/above.rs`). A pointer to a part
//! that may be below `c` does not.

use std::fs;
use std::process::Command;

use super::rejected;
use crate::backend_audit::{check_all, modes};
use crate::{bin_path, temp_test_dir, TestDir};

#[test]
fn remove_after_a_cursor() {
    check_all("cursor_remove_after_a_cursor", r#"
struct Node { val: int; own next: *Node; }
fn remove(own h: *Node, v: int) -> *Node { if h == null { return null; } if h.val == v { return move h.next; } h.next = remove(move h.next, v); return h; }
fn append(h: *Node, v: int) { let c = h; while c.next != null { c = c.next; } c.next = new Node { val: v, next: null }; }
fn remove_after(h: *Node, v: int) { let c = h; while c.next != null { if c.next.val == v { let rest = move c.next.next; c.next = move rest; } else { c = c.next; } } }
fn main() { let h = new Node { val: 1, next: null }; append(h, 2); append(h, 3); append(h, 4); h = remove(move h, 2); remove_after(h, 3); let c = h; while c != null { println(c.val); c = c.next; } }
"#, "1\n4\n");
}

#[test]
fn insert_in_order() {
    check_all("cursor_insert_in_order", r#"
struct Node { val: int; own next: *Node; }
struct List { own head: *Node; }
impl List { fn insert(self, v: int) {
    if self.head == null || self.head.val >= v { self.head = new Node { val: v, next: move self.head }; return; }
    let c = self.head;
    while c.next != null && c.next.val < v { c = c.next; }
    c.next = new Node { val: v, next: move c.next };
} }
fn main() { let l = new List { head: null }; for v in [5, 1, 3, 4] { l.insert(v); } let c = l.head; while c != null { print(c.val, ""); c = c.next; } println(""); }
"#, "1 3 4 5 \n");
}

#[test]
fn remove_with_a_previous_node() {
    check_all("cursor_remove_with_a_previous_node", r#"
struct Node { val: int; own next: *Node; }
struct List { own head: *Node; }
impl List { fn remove(self, v: int) -> bool {
    let prev: *Node = null; let cur = self.head;
    while cur != null {
        if cur.val == v {
            if prev == null { self.head = move cur.next; } else { prev.next = move cur.next; }
            return true;
        }
        prev = cur; cur = cur.next;
    }
    return false;
} }
fn main() { let l = new List { head: new Node { val: 1, next: new Node { val: 2, next: new Node { val: 3, next: null } } } }; println(l.remove(2), l.remove(9), l.remove(1)); println(l.head.val); }
"#, "true false true\n3\n");
}

#[test]
fn remove_every_match() {
    check_all("cursor_remove_every_match", r#"
struct Node { val: int; own next: *Node; }
fn drop_even(h: *Node) -> int {
    let prev = h; let n = 0;
    while prev.next != null {
        if prev.next.val % 2 == 0 { prev.next = move prev.next.next; n += 1; } else { prev = prev.next; }
    }
    return n;
}
fn main() { let h = new Node { val: 1, next: new Node { val: 2, next: new Node { val: 4, next: new Node { val: 5, next: null } } } }; println(drop_even(h)); println(h.next.val); }
"#, "2\n5\n");
}

#[test]
fn grow_a_trie_through_a_cursor() {
    check_all("cursor_grow_a_trie_through_a_cursor", r#"
import std/map { Map, new_map };
struct Trie { own kids: *Map<int, *Trie>; end: bool; }
fn trie() -> *Trie { return new Trie { kids: new_map<int, *Trie>(), end: false }; }
fn add(t: *Trie, w: str) { let c = t; for i in 0..w.len { let k = w[i] as int; if !c.kids.contains(k) { c.kids.insert(k, trie()); } c = c.kids.at(k); } c.end = true; }
fn has(t: *Trie, w: str) -> bool { let c = t; for i in 0..w.len { let k = w[i] as int; if !c.kids.contains(k) { return false; } c = c.kids.at(k); } return c.end; }
fn main() { let t = trie(); add(t, "car"); add(t, "cat"); println(has(t, "cat"), has(t, "ca")); }
"#, "true false\n");
}

#[test]
fn drop_duplicates() {
    check_all("cursor_drop_duplicates", r#"
struct Node { val: int; own next: *Node; }
fn dedupe(h: *Node) { let c = h; while c != null && c.next != null { if c.val == c.next.val { c.next = move c.next.next; } else { c = c.next; } } }
fn main() { let h = new Node { val: 1, next: new Node { val: 1, next: new Node { val: 2, next: null } } }; dedupe(h); println(h.next.val, h.next.next == null); }
"#, "2 true\n");
}

const LIST: &str = r#"
struct Node { val: int; own next: *Node; }
struct L { own head: *Node; }
fn mk(n: int) -> *Node { if n == 0 { return null; } return new Node { val: n, next: mk(n - 1) }; }
"#;

/// Refuses each of these functions after `LIST`.
fn refused(cases: &[(&str, &str)]) {
    for (name, program) in cases {
        rejected(&format!("cursor_{name}"), &format!("{LIST}{program}"), "E0406", &[]);
    }
}

#[test]
fn a_part_below_the_cursor_ends() {
    refused(&[
        ("loop_child", r#"fn main() { let h = mk(5); let c = h; let d = h; while c.next != null { d = c.next; c.next = move c.next.next; println(d.val); } }"#),
        ("copy_child", r#"fn main() { let h = mk(5); let p = h; let c = p.next; let q = c; p.next = null; println(q.val); }"#),
        ("up", r#"fn main() { let h = mk(5); let p = h; let c = p.next; c.next = null; println(p.val); let e = p; e.next = null; println(c.val); }"#),
        ("swapped", r#"fn main() { let h = mk(5); let a = h; let b = h.next; let i = 0; while i < 2 { a.next = null; println(b.val); let t = a; a = b; b = t; i += 1; } }"#),
        ("null_prev", r#"fn main() { let l = new L { head: mk(4) }; let prev: *Node = null; let i = 0; while i < 3 { let c = l.head; c.next = null; if prev != null { println(prev.val); } prev = l.head; l.head = mk(2); prev = l.head.next; i += 1; } }"#),
        ("join", r#"fn main() { let h = mk(5); let c = h; let p = h.next; if h.val == 5 { c = h; } else { p = h; } c.next = null; println(p.val); }"#),
        ("two_lists", r#"fn main() { let a = mk(3); let b = mk(3); let c = a; let i = 0; while i < 2 { c.next = move b; b = mk(2); let d = c.next; c.next = null; println(d.val); i += 1; } }"#),
        ("walk_two", r#"fn main() { let h = mk(6); let slow = h; let fast = h; while fast != null && fast.next != null { slow = fast; fast = fast.next.next; slow.next = null; } println(slow.val); if fast != null { println(fast.val); } }"#),
        ("loop_prev_freed", r#"fn main() { let l = new L { head: mk(5) }; let prev: *Node = null; let cur = l.head; while cur != null { let n = cur.next; prev = cur; if cur.val == 3 { l.head = null; println(prev.val); } cur = n; } }"#),
    ]);
}

#[test]
fn a_node_put_below_its_own_part() {
    refused(&[
        ("self", r#"fn main() { let a = mk(3); let b = a; a.next = move a; println(b.val); }"#),
        ("self_b", r#"fn main() { let a = mk(3); let b = a; b.next = move a; println(b.val); b.next = null; println(b.val); }"#),
        ("inner", r#"fn main() { let t = mk(3); let c = t.next; c.next = move t; println(c.val); c.next = null; println(c.val); }"#),
        ("field_c", r#"fn main() { let l = new L { head: mk(3) }; let c = l.head; c.next = move l.head; println(c.val); c.next = null; println(c.val); }"#),
        ("field_in", r#"fn main() { let l = new L { head: mk(3) }; let c = l.head.next; c.next = move l.head; println(c.val); c.next = null; println(c.val); }"#),
        ("tmp", r#"fn main() { let l = new L { head: mk(3) }; let c = l.head.next; let t = move l.head; c.next = move t; println(c.val); c.next = null; println(c.val); }"#),
        ("call", r#"fn f(p: *Node, own q: *Node) { p.next = q; println(p.val); p.next = null; println(p.val); } fn main() { let t = mk(3); f(t.next, move t); }"#),
        ("call_same", r#"fn f(p: *Node, own q: *Node) { p.next = q; println(p.val); p.next = null; println(p.val); } fn main() { let t = mk(3); f(t, move t); }"#),
        ("field_call", r#"fn f(p: *Node, own q: *Node) { p.next = q; println(p.val); p.next = null; println(p.val); } fn main() { let l = new L { head: mk(3) }; f(l.head.next, move l.head); }"#),
        ("mid", r#"fn main() { let l = new L { head: mk(4) }; let c = l.head.next; let d = c.next; d.next = move l.head.next; println(d.val); d.next = null; println(d.val); }"#),
        ("callee_take", r#"fn g(l: *L, c: *Node) { c.next = move l.head; println(c.val); c.next = null; println(c.val); } fn main() { let l = new L { head: mk(4) }; g(l, l.head.next); println(l.head == null); }"#),
        ("rec", r#"fn h(l: *L, c: *Node) { let t = move l.head; c.next = t; println(c.val); c.next = null; println(c.val); } fn main() { let l = new L { head: mk(4) }; h(l, l.head); }"#),
        ("cycle_rel", r#"fn main() { let l = new L { head: mk(4) }; let prev = l.head; let cur = prev.next; let t = move l.head; cur.next = move t; cur.next = null; println(prev.val); }"#),
    ]);
    // Here `move` already leaves `null` on the way to the field.
    let empty = r#"fn main() { let l = new L { head: mk(3) }; l.head.next = move l.head; println(l.head == null); }"#;
    rejected("cursor_empty", &format!("{LIST}{empty}"), "E0409", &[]);
}

const TREE: &str = r#"
struct N { val: int; own left: *N; own right: *N; }
struct L { own head: *N; }
fn leaf(v: int) -> *N { return new N { val: v, left: null, right: null }; }
fn mk() -> *L { let l = new L { head: leaf(1) }; l.head.left = leaf(2); l.head.left.right = leaf(3); return l; }
fn rot(l: *L) { let h = move l.head; let x = move h.left; h.left = move x.right; x.right = move h; l.head = move x; }
fn rotn(own h: *N) -> *N { let x = move h.left; h.left = move x.right; x.right = move h; return x; }
fn turn(o: *N) { let h = move o.left; o.left = rotn(move h); }
"#;

/// A rotation turns the order of two nodes around, so it has to end both.
#[test]
fn a_rotation_ends_the_cursors() {
    let cases = [
        r#"fn main() { let l = mk(); let p = l.head; let c = p.left; rot(l); c.right = null; println(p.val); }"#,
        r#"fn main() { let l = mk(); let p = l.head; let c = p.left; let h = move l.head; let x = move h.left; h.left = move x.right; x.right = move h; l.head = move x; c.right = null; println(p.val); }"#,
        r#"fn main() { let l = mk(); let p = l.head; let c = p.left; l.head = rotn(move l.head); c.right = null; println(p.val); }"#,
        r#"fn main() { let o = leaf(0); let l = mk(); o.left = move l.head; let p = o.left; let c = p.left; turn(o); c.right = null; println(p.val); }"#,
        r#"fn main() { let o = mk(); let l = new N { val: 9, left: move o.head, right: null }; let q = l; let p = q.left; let c = p.left; q.left = rotn(move q.left); c.right = null; println(p.val); }"#,
        r#"fn main() { let h = move mk().head; let p = h; let c = p.left; h = rotn(move h); c.right = null; println(p.val); }"#,
        r#"fn main() { let l = mk(); let p = l.head; let c = p.left; let i = 0; while i < 2 { rot(l); c.right = null; println(p.val); p = l.head; c = p; i += 1; } }"#,
    ];
    for (index, program) in cases.iter().enumerate() {
        rejected(&format!("cursor_rotation_{index}"), &format!("{TREE}{program}"), "E0406", &["freed"]);
    }
}

const PARTS: &str = r#"
struct Row { own city: str; n: int; own next: *Row; }
fn mk(n: int) -> Row { return Row { city: f"city {n}", n: n, next: null }; }
impl Row { fn change(self) -> int { self.city = f"new{self.n}"; return 1; } }
fn show(r: Row, n: int) { println(r.city, n); }
struct D { v: int; own next: *D; prev: *D; }
fn cut(n: *D) { n.prev.next = null; }
fn d3() -> *D { let a = new D { v: 1, next: null, prev: null }; a.next = new D { v: 2, next: null, prev: a }; a.next.next = new D { v: 3, next: null, prev: a.next }; return a; }
fn wipe(x: str[]) -> int { x[0] = f"w{x.len}"; return 1; }
fn show2(s: str, n: int) { println(s, n); }
"#;

/// The copy of a struct by value shares its memory, and a way back through a
/// plain field leads to the node itself: neither is above what it frees.
#[test]
fn a_copy_and_a_way_back_are_not_above() {
    let cases = [
        r#"fn main() { let r = mk(1); let b = r; r.city = f"n{1}"; println(b.city); }"#,
        r#"fn main() { let r = mk(1); show(r, r.change()); }"#,
        r#"fn main() { let r = mk(1); let b = r; let i = 0; while i < 2 { println(b.city); r.change(); i += 1; } }"#,
        r#"fn main() { let h = d3(); let c = h.next; let p = c; cut(c); println(p.v); }"#,
        r#"fn main() { let h = d3(); let c = h.next; let p = c; c = c.next; cut(c); println(p.v); println(c.v); }"#,
        r#"fn main() { let h = d3(); let c = h.next; let p = c; c.prev.next = null; println(p.v); }"#,
        r#"fn main() { let r = new Row { city: f"x{1}", n: 1, next: null }; let v = [f"a{1}"]; let w = v; let s = w[0]; wipe(v); println(s); }"#,
        r#"fn main() { let v = [f"a{1}"]; show2(v[0], wipe(v)); }"#,
        r#"struct H { row: Row; } fn main() { let h = new H { row: mk(1) }; let b = h.row; let k = h; h.row.city = f"z{1}"; println(k.row.n); println(b.city); }"#,
        r#"fn main() { let r = mk(1); r.next = new Row { city: "a", n: 2, next: null }; let b = r; let q = b.next; r.next = null; println(q.n); }"#,
    ];
    for (index, program) in cases.iter().enumerate() {
        rejected(&format!("cursor_part_{index}"), &format!("{PARTS}{program}"), "E0406", &[]);
    }
}

const TIED: &str = "
struct N { v: int; own next: *N; prev: *N; o: *N; }
struct L { own head: *N; tail: *N; }
fn n(v: int) -> *N { return new N { v: v, next: null, prev: null, o: null }; }
fn mk(k: int) -> *L { let l = new L { head: null, tail: null }; let i = k; while i > 0 { let x = n(i); x.next = move l.head; if x.next != null { x.next.prev = x; } l.head = x; i -= 1; } return l; }
fn pair(own a: *N, own b: *N) -> *N { a.prev = b; a.next = b; return a; }
";

/// A plain field of a node may point to another node below it. A cut there
/// must not count as one that spares what the node itself can read.
#[test]
fn a_plain_field_below_the_cut() {
    let cases = [
        "fn main() { let l = mk(1); let x = n(7); let y = n(8); x.prev = y; x.next = y; l.head = x; l.head.next = null; println(l.head.prev.v); }",
        "fn main() { let l = mk(4); let a = move l.head; l.head = move a.next; a.next = null; let b = l.head; let c = move b.next; b.next = a; b.next.next = c; b.next = null; println(b.prev.v); }",
        "fn main() { let l = mk(1); l.head = pair(n(1), n(2)); l.head.next = null; println(l.head.prev.v); }",
        "fn main() { let l = mk(3); let c = l.head; c.o = c.next.next; let d = c.next; d.next = null; println(c.o.v); }",
        "fn main() { let l = mk(3); let a = move l.head; let b = move a.next; b.o = a; a.next = move b.next; b.next = move a; l.head = move b; l.head.next = null; println(l.head.o.v); }",
    ];
    for (index, program) in cases.iter().enumerate() {
        rejected(&format!("cursor_tied_{index}"), &format!("{TIED}{program}"), "E0406", &[]);
    }
}

/// `v[i] = v[i];` releases nothing. Another index may be another element.
#[test]
fn an_element_stored_where_it_is() {
    let src = r#"
fn keep(v: str[], i: int) { v[i] = v[i]; }
fn put(v: str[], i: int, j: int) { let old = v[i]; v[i] = v[j]; println(old, v[i]); }
fn main() {
    let v = [f"a{1}", f"b{2}"];
    keep(v, 1); v[0] = v[0]; println(v[0], v[1]);
    put(v, 0, 1); put(v, 1, 1);
    let m = [[1], [2, 3]]; m[1] = m[1]; println(m[1].len);
}
"#;
    check_all("element_same", src, "a1 b2\na1 b2\nb2 b2\n2\n");
    // The index is still checked, before the program runs or while it does.
    let outside = r#"fn main() { let v = [f"a{1}", f"b{2}"]; let i = v.len; v[i] = v[i]; println(v[0]); }"#;
    rejected("element_outside", outside, "E0405", &["array index out of bounds"]);
    let dir = TestDir(temp_test_dir("element_outside_run"));
    fs::write(dir.0.join("main.qed"), src.replace("keep(v, 1);", "keep(v, v.len);")).unwrap();
    for (mode, opts) in modes() {
        let bin = bin_path(&dir.0, "app");
        qed::compile_to_binary(&dir.0.join("main.qed"), &bin, &opts).unwrap_or_else(|e| panic!("{mode}: {e}"));
        let output = Command::new(&bin).output().unwrap();
        let text = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(1), "{mode}: {text}");
        assert!(text.contains("array index out of bounds"), "{mode}: {text}");
    }
}

/// The object that a closure changes has no statement of its own to point at.
#[test]
fn the_message_names_the_cut_in_a_closure() {
    let src = "struct N { val: int; own next: *N; o: *N; }
struct L { own head: *N; tail: *N; }
fn n(v: int, own next: *N) -> *N { return new N { val: v, next: next, o: null }; }
fn mk() -> *L { let l = new L { head: n(1, n(2, n(3, null))), tail: null }; l.tail = l.head.next.next; return l; }
fn main() {
    let l = mk();
    let c = fn() {
        if l.tail != null { l.tail.o = l.tail.next; l.tail.o = null; l.tail.next = null; }
    };
    c(); println(l.head.val);
}";
    rejected("cursor_closure_place", src, "E0406", &[":8:"]);
}
