//! The rest of a list becomes the new list. Only if it came right behind the
//! first node, that node alone is lost.

use super::{rejected, runs_unowned};

const COMMON: &str = r#"
struct L { own head: *N; tail: *N; cur: *N; }
struct Box { list: *L; }
fn show(n: *N) { if n == null { println("null"); } else { println(n.val, n.name); } }
"#;

/// 1, 2, 3 in a list, `tail` at 3.
const LIST: &str = r#"
struct N { val: int; own name: str; own next: *N; }
fn node(v: int, own next: *N) -> *N { return new N { val: v, name: f"n{v}", next: move next }; }
fn list() -> *L { let l = new L { head: node(1, node(2, node(3, null))), tail: null, cur: null }; l.tail = l.head.next.next; return l; }
"#;

/// The same, and 4 is a child of 2.
const TREE: &str = r#"
struct N { val: int; own name: str; own next: *N; own kid: *N; }
fn node(v: int, own next: *N) -> *N { return new N { val: v, name: f"n{v}", next: move next, kid: null }; }
fn list() -> *L { let l = new L { head: node(1, node(2, node(3, null))), tail: null, cur: null }; l.head.next.kid = node(4, null); l.tail = l.head.next.next; return l; }
"#;

fn source(nodes: &str, body: &str) -> String {
    format!("{COMMON}{nodes}\nfn main() {{ let l = list(); {body} }}\n")
}

fn refused(nodes: &str, cases: &[(&str, &str)]) {
    for (name, body) in cases {
        rejected(&format!("front_{name}"), &source(nodes, body), "E0406", &[]);
    }
}

fn accepted(nodes: &str, cases: &[(&str, &str, &str)]) {
    for (name, body, expected) in cases {
        runs_unowned(&format!("front_{name}"), &source(nodes, body), expected);
    }
}

#[test]
fn a_rest_from_further_along_frees_all_before_it() {
    refused(LIST, &[
        ("cursor", "l.cur = l.head.next; l.tail = l.cur; let r = move l.cur.next; l.head = move r; show(l.tail);"),
        ("local", "l.tail = l.head.next; let c = l.head.next; let r = move c.next; l.head = move r; show(l.tail);"),
        ("direct", "l.tail = l.head.next; let c = l.head.next; l.head = move c.next; show(l.tail);"),
        ("path", "l.tail = l.head.next; l.head = move l.head.next.next; show(l.tail);"),
        ("walked", "l.tail = l.head.next; let c = l.head; c = c.next; l.head = move c.next; show(l.tail);"),
        ("behind", "let b = new Box { list: l }; l.tail = l.head.next; let r = move b.list.head.next.next; b.list.head = move r; show(b.list.tail);"),
    ]);
}

#[test]
fn another_branch_becomes_the_list() {
    refused(TREE, &[
        ("kid", "l.cur = l.head.next; let r = move l.cur.kid; l.head = move r; show(l.tail);"),
        ("kid_direct", "l.head = move l.head.next.kid; show(l.tail);"),
        ("kid_of_first", "l.head = move l.head.kid; show(l.tail);"),
    ]);
}

#[test]
fn the_first_node_can_be_taken_out() {
    accepted(LIST, &[
        ("pop", "let r = move l.head.next; l.head = move r; show(l.tail);", "3 n3\n"),
        ("pop_direct", "l.head = move l.head.next; show(l.tail);", "3 n3\n"),
        ("pop_named", "let n = l.head; let r = move n.next; l.head = move r; show(l.tail);", "3 n3\n"),
        ("pop_loop", "let i = 0; while i < 2 && l.head != null { let n = l.head; l.head = move n.next; i = i + 1; } show(l.tail);", "3 n3\n"),
        ("pop_behind", "let b = new Box { list: l }; b.list.head = move b.list.head.next; show(b.list.tail);", "3 n3\n"),
        ("set_again", "l.cur = l.head.next; let r = move l.cur.next; l.head = move r; l.tail = l.head; show(l.tail);", "3 n3\n"),
    ]);
    accepted(TREE, &[
        ("no_kid", "if l.head.kid == null { l.head = move l.head.next; } else { l.tail = null; } show(l.tail);", "3 n3\n"),
    ]);
}

const BOX: &str = "let b = new Box { list: l };";

#[test]
fn a_variable_takes_nodes_from_behind_a_plain_field() {
    for (name, body) in [
        ("freed", "let r = move b.list.head.next; r = null; show(b.list.tail);"),
        ("all", "let r = move b.list.head; r = null; show(b.list.tail);"),
        ("scope", "if b.list.cur == null { let r = move b.list.head.next; } show(b.list.tail);"),
        ("other", "let r = move b.list.head.next; let k = list(); k.head = r; k.head = null; show(b.list.tail);"),
    ] {
        rejected(&format!("front_box_{name}"), &source(LIST, &format!("{BOX} {body}")), "E0406", &[]);
    }
    for (name, body) in [
        ("rest", "let r = move b.list.head.next; b.list.head = r; show(b.list.tail);"),
        ("node", "let n = move b.list.head; b.list.head = move n.next; show(b.list.tail);"),
        ("block", "if b.list.head != null { let n = move b.list.head; b.list.head = move n.next; } show(b.list.tail);"),
        ("inside", "b.list.head.next = move b.list.head.next.next; show(b.list.tail);"),
        ("insert", "let r = move b.list.head.next; b.list.head.next = node(9, r); show(b.list.tail);"),
        ("kept", "let r = move b.list.head.next; show(b.list.tail);"),
    ] {
        runs_unowned(&format!("front_box_{name}"), &source(LIST, &format!("{BOX} {body}")), "3 n3\n");
    }
}
