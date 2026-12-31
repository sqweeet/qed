//! Chains whose owner is hard to see: a list behind a plain field of a local,
//! nodes that a variable or a closure took out of the list.

use super::{rejected, runs_unowned};

const HEAD: &str = r#"
struct N { val: int; own name: str; own next: *N; own kid: *N; up: *N; }
struct L { own head: *N; tail: *N; cur: *N; }
struct Box { list: *L; at: *N; }
fn node(v: int) -> *N { return new N { val: v, name: f"n{v}", next: null, kid: null, up: null }; }
fn row(v: int) -> *N { let n = node(v); n.next = node(v + 1); n.next.up = n; n.next.next = node(v + 2); n.kid = node(v + 3); n.kid.up = n; return n; }
fn list(v: int) -> *L { let l = new L { head: row(v), tail: null, cur: null }; l.tail = l.head.next.next; return l; }
fn show(n: *N) { if n == null { println("null"); } else { println(n.val, n.name); } }
fn push(l: *L, v: int) { let n = node(v); if l.head == null { l.head = move n; l.tail = l.head; } else if l.tail != null && l.tail.next == null { l.tail.next = move n; l.tail = l.tail.next; } }
fn front(l: *L, v: int) { let n = node(v); n.next = move l.head; l.head = move n; }
fn cut(n: *N) { n.next = null; }
fn clear(l: *L) { l.head = null; l.tail = null; l.cur = null; }
fn flip(l: *L) { let done: *N = null; let n = move l.head; for i in 0..9 { if n != null { let x = move n.next; n.next = move done; done = move n; n = move x; } } l.head = move done; }
struct Two { a: *L; b: *L; at: *N; }
fn set(l: *L) { l.tail = l.head; }
fn tail(l: *L) { show(l.tail); }
fn fill(l: *L) { let i = 0; while i < 3 { let n = node(i); if l.head == null { l.head = n; l.tail = l.head; } else { l.tail.next = n; l.tail = l.tail.next; } i = i + 1; } }
"#;

fn source(items: &str, body: &str) -> String {
    format!("{HEAD}{items}\nfn main() {{ {body} }}\n")
}

fn refused(cases: &[(&str, &str)]) {
    for (name, body) in cases {
        rejected(&format!("holder_{name}"), &source("", body), "E0406", &[]);
    }
}

fn accepted(cases: &[(&str, &str, &str)]) {
    for (name, body, expected) in cases {
        runs_unowned(&format!("holder_{name}"), &source("", body), expected);
    }
}

#[test]
fn the_list_is_behind_a_plain_field() {
    refused(&[
        ("chain", "let l = list(1); let b = new Box { list: l, at: null }; b.list.head = node(11); show(b.list.tail);"),
        ("null", "let l = list(1); let b = new Box { list: l, at: null }; b.list.head = null; show(b.list.tail);"),
        ("cut", "let l = list(1); let b = new Box { list: l, at: null }; b.list.head.next = null; show(b.list.tail);"),
        ("call", "let l = list(1); let b = new Box { list: l, at: null }; front(b.list, 4); b.list.head = null; tail(b.list);"),
        ("at", "let l = list(1); let b = new Box { list: l, at: null }; b.at = b.list.tail; b.list.head = null; show(b.at);"),
        ("behind_if", "let l = list(1); let b = new Box { list: l, at: null }; if b.list.head.val > 0 { b.list.head = null; } show(b.list.tail);"),
        ("cutcall", "let l = list(1); let b = new Box { list: l, at: null }; cut(b.list.head); show(b.list.tail);"),
        ("stale", "let l = list(1); let b = new Box { list: l, at: null }; b.list.tail = b.list.head.next; b.list.head = null; show(b.list.tail);"),
        ("thru", "let l = list(1); let b = new Box { list: l, at: null }; let m = b.list; m.head = node(11); show(m.tail);"),
        ("other", "let l = list(1); let b = new Box { list: l, at: null }; let c = new Box { list: null, at: null }; c.at = b.list.tail; b.list.head = null; show(c.at);"),
    ]);
}

#[test]
fn a_list_behind_a_plain_field_can_be_changed() {
    accepted(&[
        ("set", "let l = list(1); let b = new Box { list: l, at: null }; b.list.head = node(11); b.list.tail = b.list.head; show(b.list.tail);", "11 n11\n"),
        ("before", "let l = list(1); let b = new Box { list: l, at: null }; b.list.tail = null; b.list.head = null; show(b.list.tail);", "null\n"),
        ("setcall", "let l = list(1); let b = new Box { list: l, at: null }; b.list.head = node(11); set(b.list); show(b.list.tail);", "11 n11\n"),
        ("clear", "let l = list(1); let b = new Box { list: l, at: null }; clear(b.list); show(b.list.tail);", "null\n"),
        ("push", "let l = list(1); let b = new Box { list: l, at: null }; push(b.list, 7); show(b.list.tail);", "7 n7\n"),
        ("pushin", "let l = list(1); let b = new Box { list: l, at: null }; b.list.tail.next = node(9); b.list.tail = b.list.tail.next; show(b.list.tail);", "9 n9\n"),
        ("pop", "let l = list(1); let b = new Box { list: l, at: null }; let d = move b.list.head; b.list.head = move d.next; show(b.list.tail);", "3 n3\n"),
        ("front", "let l = list(1); let b = new Box { list: l, at: null }; front(b.list, 3); show(b.list.tail);", "3 n3\n"),
        ("fill", "let l = list(1); let b = new Box { list: l, at: null }; b.list.tail = null; b.list.head = null; fill(b.list); show(b.list.tail);", "2 n2\n"),
        ("loop", "let l = list(1); let b = new Box { list: l, at: null }; let i = 0; while i < 3 { b.list.tail.next = node(i); b.list.tail = b.list.tail.next; i = i + 1; } show(b.list.tail);", "2 n2\n"),
        ("at", "let l = list(1); let b = new Box { list: l, at: null }; b.at = b.list.tail; show(b.at);", "3 n3\n"),
        ("at2", "let l = list(1); let b = new Box { list: l, at: null }; b.at = b.list.tail; b.at = null; b.list.head = null; show(b.at);", "null\n"),
        ("swap", "let l = list(1); let b = new Box { list: l, at: null }; let k = list(5); b.list.head = node(11); b.list = k; show(b.list.tail);", "7 n7\n"),
        ("two", "let l = list(1); let b = new Box { list: l, at: null }; let k = list(5); let m = list(8); let w = new Two { a: k, b: m, at: null }; w.a.head = null; show(w.b.tail);", "10 n10\n"),
        ("flip", "let l = list(1); let b = new Box { list: l, at: null }; flip(b.list); b.list.tail = b.list.head; show(b.list.tail);", "3 n3\n"),
    ]);
}

#[test]
fn a_variable_took_the_nodes() {
    refused(&[
        ("all", "let l = list(1); let r = move l.head; r = null; show(l.tail);"),
        ("rest", "let l = list(1); let r = move l.head.next; r = null; show(l.tail);"),
        ("scope", "let l = list(1); if l.cur == null { let r = move l.head; } show(l.tail);"),
        ("closure", "let l = list(1); let n = move l.head; let r = fn() { n = null; }; if n == null { return; } r(); show(l.tail);"),
    ]);
}

#[test]
fn nodes_that_come_back_are_right() {
    accepted(&[
        ("back", "let l = list(1); let r = move l.head; l.head = move r; show(l.tail);", "3 n3\n"),
        ("rest_back", "let l = list(1); let r = move l.head.next; l.head.next = move r; show(l.tail);", "3 n3\n"),
        ("still_there", "let l = list(1); let r = move l.head; show(l.tail); show(r);", "3 n3\n1 n1\n"),
        ("early_store", "let l = list(1); let n = node(7); l.tail = null; l.head = move n; l.tail = l.head; show(l.tail);", "7 n7\n"),
    ]);
}

#[test]
fn the_error_names_the_line_that_frees_the_nodes() {
    let body = "\nlet l = list(1);\nlet r = move l.head;\nr = null;\nshow(l.tail);\n";
    let program = source("", body);
    let line = 1 + program.lines().position(|text| text == "r = null;").unwrap();
    rejected("holder_line", &program, "E0406", &[&format!("line {line} may release")]);
}
