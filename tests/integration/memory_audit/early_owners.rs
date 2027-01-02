//! Plain pointers to a node that gets its owner in a later statement, as in
//! `list.tail = n; list.head = move n;` (`src/memory/analyzer/follow.rs`).

use super::{rejected, runs};
use crate::backend_audit::check_all;

const HEAD: &str = "
struct Node { val: int; own next: *Node; prev: *Node; }
struct List { own head: *Node; tail: *Node; }
fn node(v: int) -> *Node { return new Node { val: v, next: null, prev: null }; }
fn list() -> *List { return new List { head: null, tail: null }; }
fn back(l: *List) { let c = l.tail; while c != null { print(c.val, \"\"); c = c.prev; } println(\"\"); }
";
const ONE: &str = "fn main() { let l = list(); f(l); if l.tail != null { println(l.tail.val); } }";
const SAME: &str = "fn main() { let l = list(); f(l, l); if l.tail != null { println(l.tail.val); } }";

fn bad(name: &str, body: &str, main: &str, part: &str) {
    rejected(name, &format!("{HEAD}{body}\n{main}"), "E0406", &[part]);
}

#[test]
fn doubly_linked_list() {
    check_all("early_doubly_linked", &format!("{HEAD}{}", r#"
impl List {
    fn push_front(self, v: int) {
        let n = new Node { val: v, next: move self.head, prev: null };
        if n.next != null { n.next.prev = n; } else { self.tail = n; }
        self.head = move n;
    }
    fn push_back(self, v: int) {
        let n = new Node { val: v, next: null, prev: self.tail };
        if self.tail == null { self.tail = n; self.head = move n; }
        else { let old = self.tail; self.tail = n; old.next = move n; }
    }
    fn pop_front(self) -> int {
        let n = move self.head;
        if n == null { return -1; }
        if n.next != null { n.next.prev = null; } else { self.tail = null; }
        self.head = move n.next;
        return n.val;
    }
}
fn main() {
    let l = list();
    for i in 1..4 { l.push_front(i); l.push_back(10 * i); }
    back(l);
    println(l.pop_front(), l.pop_front()); back(l);
    while l.head != null { l.pop_front(); }
    println(l.pop_front(), l.tail == null);
}
"#), "30 20 10 1 2 3 \n3 2\n30 20 10 1 \n-1 true\n");
}

#[test]
fn pointers_follow_the_node() {
    runs("early_loop", &format!("{HEAD}{}", "
fn fill(l: *List) { for i in 0..3 { let n = new Node { val: i, next: move l.head, prev: null }; if n.next == null { l.tail = n; } l.head = move n; } }
fn main() { let l = list(); fill(l); println(l.head.val, l.tail.val); }"), "2 0\n");
    runs("early_owned_parameter", &format!("{HEAD}{}", "
fn put(l: *List, own n: *Node) { l.tail = n; l.head = n; }
fn main() { let l = list(); put(l, node(4)); println(l.tail.val); }"), "4\n");
    runs("early_same_object", &format!("{HEAD}{}", "
fn put(l: *List, q: *List) { let n = node(5); l.tail = n; l.head = move n; println(q.tail.val); }
fn main() { let l = list(); put(l, l); println(l.tail.val); }"), "5\n5\n");
    runs("early_local_list", &format!("{HEAD}{}", "
fn main() { let l = list(); let n = node(6); let c = n; l.tail = n; l.head = move n; c.val += 1; println(l.tail.val, l.head.val, c.val); }"), "7 7 7\n");
}

#[test]
fn the_node_gets_no_owner_there() {
    let early = "a value borrowed from 'n' does not live long enough";
    bad("early_one_path", "fn f(l: *List) { let n = node(1); l.tail = n; if l.head == null { l.head = move n; } }", ONE, early);
    bad("early_return", "fn f(l: *List) { let n = node(1); l.tail = n; if l.head == null { return; } l.head = move n; }", ONE, early);
    bad("early_free", "fn f(l: *List) { let n = node(1); l.tail = n; free(n); }", ONE, early);
    bad("early_other_list", "fn f(l: *List) { let n = node(1); let o = list(); l.tail = n; o.head = move n; }", ONE, early);
    bad("early_in_a_loop", "fn f(l: *List) { let n = node(1); for i in 0..2 { l.tail = n; } l.head = move n; }", ONE, early);
}

#[test]
fn the_node_ends_after_the_move() {
    bad("early_released", "fn f(l: *List) { let n = node(1); l.tail = n; l.head = move n; l.head = null; }", ONE, "points to freed memory");
    bad("early_copy", "fn f(l: *List) { let n = node(1); let c = n; l.tail = n; l.head = move n; l.head = null; println(c.val); }", ONE, "'c' points to freed memory");
    bad("early_local_released", "", "fn main() { let l = list(); let n = node(1); l.tail = n; l.head = move n; l.head = null; println(l.tail.val); }", "points to freed memory");
}

/// `w.list` is the same list, but a pointer read there looks like a borrow of `w`.
#[test]
fn a_pointer_read_before_the_move() {
    let main = "fn main() { let l = list(); let w = new Box { list: l }; f(l, w); println(l.head.val); }";
    for (name, rest, part) in [
        ("after", "l.head = move n; l.head.next = null;", "points to freed memory"),
        ("before", "n.next = null; l.head = move n;", "a value borrowed from 'n' does not live long enough"),
    ] {
        let body = format!("struct Box {{ list: *List; }}
fn f(l: *List, w: *Box) {{ let n = node(1); n.next = node(2); l.tail = n; w.list.tail = w.list.tail.next; {rest} println(l.tail.val); }}");
        bad(&format!("early_read_{name}"), &body, main, part);
    }
}

/// The other parameter is the same list, so it reads the pointer in between.
#[test]
fn another_way_to_the_node() {
    bad("early_part", "fn f(l: *List, q: *List) { let n = node(1); n.next = node(2); l.tail = n; let t = q.tail.next; n.next = null; l.head = move n; println(t.val); }", SAME, "points to freed memory");
    bad("early_neighbour", "fn f(l: *List, q: *List) { let m = node(7); let n = node(1); n.prev = m; l.tail = n; let t = q.tail.prev; n.prev = null; m = null; l.head = move n; println(t.val); }", SAME, "does not live long enough");
    bad("early_seen", "fn f(l: *List, q: *List) { let n = node(1); l.tail = n; l.head = move n; let t = q.tail; l.head = null; println(t.val); }", SAME, "points to freed memory");
}
