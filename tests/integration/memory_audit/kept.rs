//! Small forms that keep or empty a variable.

use super::{rejected, runs};

const HEAD: &str = "
struct Node { val: int; own next: *Node; prev: *Node; }
struct List { own head: *Node; tail: *Node; }
fn node(v: int) -> *Node { return new Node { val: v, next: null, prev: null }; }
fn list() -> *List { return new List { head: null, tail: null }; }
fn back(l: *List) { let c = l.tail; while c != null { print(c.val, \"\"); c = c.prev; } println(\"\"); }
";
fn bad(name: &str, body: &str, main: &str, part: &str) {
    rejected(name, &format!("{HEAD}{body}\n{main}"), "E0406", &[part]);
}

#[test]
fn a_chain_that_was_empty() {
    runs("empty_and_gone", &format!("{HEAD}{}", "
fn take(l: *List) -> int { let n = move l.head; if n == null { return -1; } l.tail = null; return n.val; }
fn main() { let l = list(); println(take(l)); l.head = node(1); l.tail = l.head; println(take(l), l.tail == null, take(l)); }"), "-1\n1 true -1\n");
    let main = "fn main() { let l = list(); l.head = node(1); l.tail = l.head; f(l); println(l.tail.val); }";
    for (name, body) in [
        ("other_path", "if n == null { println(0); }"),
        ("not_null", "if n != null { return; }"),
        ("new_value", "if n == null { n = null; }"),
        ("freed_later", "if n == null { println(0); } free(n);"),
    ] {
        let body = format!("fn f(l: *List) {{ let n = move l.head; {body} }}");
        bad(&format!("empty_{name}"), &body, main, "points to freed memory");
    }
}

#[test]
fn a_variable_assigned_to_itself() {
    runs("assigned_to_itself", "
struct Row { own name: str; }
fn main() { let s = f\"a{1}\"; s = s; let v = [Row { name: f\"b{2}\" }]; v = v; let r = new Row { name: f\"c{3}\" }; r = r; println(s, v[0].name, r.name); }", "a1 b2 c3\n");
    rejected("moved_to_itself", "
struct Row { own name: str; }
fn eat(own r: *Row) { }
fn main() { let r = new Row { name: \"a\" }; eat(move r); r = r; }", "E0405", &["'r'"]);
}
