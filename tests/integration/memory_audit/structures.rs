//! Lists and trees made of owned fields.

use super::{rejected, runs, runs_with};
use qed::protect::ProtectConfig;
use qed::prover::VerifyMode;
use qed::BuildOptions;

const LIST: &str = r#"
struct Node { val: int; own name: str; own next: *Node; }
struct List { own head: *Node; len: int; }
impl List {
    fn push(self, v: int) {
        let n = new Node { val: v, name: f"n{v}", next: null };
        n.next = move self.head;
        self.head = n;
        self.len += 1;
    }
    fn pop(self) -> int {
        if self.head == null { return -1; }
        let n = move self.head;
        self.head = move n.next;
        self.len -= 1;
        return n.val;
    }
    fn reverse(self) {
        let done: *Node = null;
        let cur = move self.head;
        while cur != null {
            let next = move cur.next;
            cur.next = move done;
            done = move cur;
            cur = move next;
        }
        self.head = move done;
    }
    fn remove(self, v: int) -> bool {
        if self.head == null { return false; }
        if self.head.val == v { let h = move self.head; self.head = move h.next; return true; }
        let at = self.head;
        while at.next != null {
            if at.next.val == v { let gone = move at.next; at.next = move gone.next; return true; }
            at = at.next;
        }
        return false;
    }
    fn show(self) { let at = self.head; while at != null { print(at.name, ""); at = at.next; } println(); }
}
"#;

const LIST_MAIN: &str = r#"
fn main() {
    let l = new List { head: null, len: 0 };
    for i in 0..6 { l.push(i); }
    l.show();
    println(l.pop(), l.len);
    l.reverse(); l.show();
    println(l.remove(2), l.remove(9), l.remove(0)); l.show();
    let n = move l.head;
    while n != null { print(n.val, ""); n = move n.next; }
    println(l.head == null);
}
"#;

const LIST_OUTPUT: &str = "n5 n4 n3 n2 n1 n0 \n5 5\nn0 n1 n2 n3 n4 \ntrue false true\nn1 n3 n4 \n1 3 4 true\n";

#[test]
fn linked_list() {
    runs("linked_list", &format!("{LIST}{LIST_MAIN}"), LIST_OUTPUT);
}

#[test]
fn linked_list_strict_and_zeroized() {
    let source = format!("{LIST}{LIST_MAIN}");
    let strict = BuildOptions { verify_mode: Some(VerifyMode::Strict), ..Default::default() };
    runs_with("linked_list_strict", &source, LIST_OUTPUT, strict);
    let mut safe = BuildOptions::default();
    safe.protect = ProtectConfig { enabled: true, seed: Some(7) };
    runs_with("linked_list_safe", &source, LIST_OUTPUT, safe);
}

#[test]
fn long_lists_and_trees_are_freed() {
    runs(
        "million_nodes",
        r#"
struct Node { val: int; own next: *Node; }
fn main() {
    let head: *Node = null;
    for i in 0..1000000 { let n = new Node { val: i, next: null }; n.next = move head; head = move n; }
    if head != null { println(head.val); }
}
"#,
        "999999\n",
    );
    runs(
        "trees",
        r#"
import std/vec { Vec, new_vec };
struct Tree { val: int; own left: *Tree; own right: *Tree; }
struct Expr { op: int; val: int; own l: *Expr; own r: *Expr; }
struct Node { val: int; own kids: *Vec<*Node>; }
fn insert(t: *Tree, v: int) {
    if v < t.val { if t.left == null { t.left = new Tree { val: v, left: null, right: null }; } else { insert(t.left, v); } }
    else { if t.right == null { t.right = new Tree { val: v, left: null, right: null }; } else { insert(t.right, v); } }
}
fn put(own t: *Tree, v: int) -> *Tree {
    if t == null { return new Tree { val: v, left: null, right: null }; }
    if v < t.val { t.left = put(move t.left, v); } else { t.right = put(move t.right, v); }
    return t;
}
fn sum(t: *Tree) -> int { if t == null { return 0; } return sum(t.left) + t.val + sum(t.right); }
fn num(v: int) -> *Expr { return new Expr { op: 0, val: v, l: null, r: null }; }
fn eval(e: *Expr) -> int { if e.op == 0 { return e.val; } return eval(e.l) + eval(e.r); }
fn main() {
    let t = new Tree { val: 50, left: null, right: null };
    for i in 0..100 { insert(t, (i * 37) % 100); }
    println(sum(t));
    let u: *Tree = null;
    for i in 0..100 { u = put(move u, (i * 37) % 100); }
    println(sum(u));
    println(eval(new Expr { op: 1, val: 0, l: num(1), r: new Expr { op: 1, val: 0, l: num(2), r: num(3) } }));
    let root = new Node { val: 1, kids: new_vec<*Node>() };
    for i in 0..3 { let k = new Node { val: i, kids: new_vec<*Node>() }; k.kids.push(new Node { val: 9, kids: new_vec<*Node>() }); root.kids.push(k); }
    println(root.kids.len);
}
"#,
        "5000\n4950\n6\n3\n",
    );
}

#[test]
fn fields_are_emptied_by_move() {
    runs(
        "emptied_fields",
        r#"
import std/vec { Vec, new_vec };
struct Buf { data: int[]; own label: str; }
fn steal(b: *Buf) -> int[] { return move b.data; }
fn main() {
    let b = new Buf { data: [1, 2, 3], label: "first" };
    let d = steal(b);
    println(d.len, b.data.len);
    let t = move b.label;
    println(t, b.label == null);
    b.label = f"{t}!";
    let v = new_vec<str>();
    v.push(move b.label);
    b.data = move d;
    println(b.data.len, v.get(0));
    free(b.data);
    println(b.data.len);
}
"#,
        "3 0\nfirst true\n3 first!\n0\n",
    );
}

#[test]
fn owned_fields_need_an_explicit_move() {
    let list = |body: &str| format!("struct Node {{ val: int; own next: *Node; peer: *Node; }}\n{body}");
    rejected(
        "pop_without_move",
        &list("fn main() { let n = new Node { val: 1, next: null, peer: null }; n.next = new Node { val: 2, next: null, peer: null }; n = n.next; println(n.val); }"),
        "E0406",
        &["'n'", "n = move n.next"],
    );
    rejected(
        "push_without_move",
        &list("struct List { own head: *Node; }
fn push(l: *List) { let n = new Node { val: 1, next: null, peer: null }; n.next = l.head; l.head = n; }
fn main() { let l = new List { head: null }; push(l); }"),
        "E0406",
        &["'l.head' is borrowed from 'l'", "move l.head"],
    );
    rejected(
        "use_after_field_move",
        &list("fn main() { let n = new Node { val: 1, next: new Node { val: 2, next: null, peer: null }, peer: null }; let p = n.next; let q = move n.next; println(p.val, q.val); }"),
        "E0406",
        &["'p' points to freed memory", "moves a part out of 'n'"],
    );
    rejected(
        "move_of_plain_field",
        &list("fn main() { let n = new Node { val: 1, next: null, peer: null }; let p = move n.peer; println(p == null); }"),
        "E0321",
        &["owned field"],
    );
    rejected(
        "move_in_contract",
        &list("fn f(n: *Node) -> bool requires (move n.next) == null { return true; }\nfn main() { println(f(new Node { val: 1, next: null, peer: null })); }"),
        "E0321",
        &["contract"],
    );
}

#[test]
fn pointers_into_a_freed_chain_end() {
    let queue = r#"
import std/vec { Vec, new_vec };
struct Item { own name: str; own next: *Item; peer: *Item; }
struct Queue { own head: *Item; tail: *Item; }
fn item(n: int) -> *Item { return new Item { name: f"i{n}", next: null, peer: null }; }
impl Queue {
    fn put(self, n: int) {
        let i = item(n);
        if self.head == null { self.head = i; self.tail = self.head; } else { self.tail.next = i; self.tail = self.tail.next; }
    }
    fn take(self) -> *Item {
        if self.head == null { return null; }
        let i = move self.head;
        self.head = move i.next;
        if self.head == null { self.tail = null; }
        return i;
    }
    fn forget(self) { if self.head == null { return; } self.head = null; }
    fn eat(self) { let all = move self.head; if all != null { println(all.name); } }
    fn clear(self) { if self.head == null { return; } self.head = null; self.tail = null; }
}
fn consume(own i: *Item) { if i != null { println(i.name); } }
fn pass(own i: *Item) { consume(move i); }
fn keep(v: *Vec<*Item>, own i: *Item) { v.push(i); }
fn queue(n: int) -> *Queue { let q = new Queue { head: null, tail: null }; for i in 0..n { q.put(i); } return q; }
"#;
    let dangling = ["points to freed memory"];
    for (name, body) in [
        ("head_set_to_null", "q.head = null;"),
        ("head_replaced", "q.head = item(7);"),
        ("head_freed", "free(q.head);"),
        ("head_moved_and_dropped", "{ let all = move q.head; }"),
        ("head_moved_and_freed", "let all = move q.head; free(all);"),
        ("in_a_method", "q.forget();"),
        ("moved_in_a_method", "q.eat();"),
        ("given_to_a_function", "pass(move q.head);"),
    ] {
        let source = format!("{queue}fn main() {{ let q = queue(3); {body} println(q.tail.name); }}");
        rejected(name, &source, "E0406", &dangling);
    }
    runs(
        "tail_follows_the_chain",
        &format!(
            r#"{queue}fn main() {{
             let q = queue(4);
             for i in 0..3 {{ let i = q.take(); print(i.name, ""); }}
             println(q.tail.name);
             q.clear(); q.put(8); println(q.tail.name, q.head.name);
             q.take(); println(q.tail == null); q.put(9); println(q.tail.name);
         }}"#
        ),
        "i0 i1 i2 i3\ni8 i8\ntrue\ni9\n",
    );
    runs(
        "chain_moves_back",
        &format!("{queue}fn main() {{ let q = queue(3); let all = move q.head; q.head = all; println(q.tail.name); q.head = move q.head.next; println(q.tail.name); }}"),
        "i2\ni2\n",
    );
    runs(
        "chain_lives_on_elsewhere",
        &format!("{queue}fn main() {{ let v = new_vec<*Item>(); let q = queue(3); keep(v, move q.head); println(q.tail.name, v.len); }}"),
        "i2 1\n",
    );
}
