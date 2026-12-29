//! Objects that borrow from themselves, as parts of other objects: they stay
//! usable while their own memory lives, and lose their borrows with it.

use super::{rejected, runs};

/// `Ed.cur` and `Ed.word` point into `Ed.first`, and `first.tag` back into `Ed`.
const HEAD: &str = r#"
import std/map { Map, new_map };
import std/option { Option };
import std/vec { Vec, new_vec };
struct Box { own name: str; own child: *Box; peer: *Box; tag: str; }
struct Ed { own first: *Box; own title: str; cur: *Box; word: str; }
struct Two { own a: *Ed; own b: *Ed; }
fn mk(n: int) -> *Box { return new Box { name: f"b{n}", child: null, peer: null, tag: "t" }; }
fn ed(n: int) -> *Ed { let e = new Ed { first: mk(n), title: f"e{n}", cur: null, word: "" }; e.mark(); return e; }
impl Ed {
    fn mark(self) { if self.first != null { self.cur = self.first; self.word = self.first.name; self.first.tag = self.title; } }
    fn show(self) { if self.cur != null { print(self.cur.name, self.word, ""); } }
}
fn strip(e: *Ed) { e.first = null; }
fn first_of(own e: *Ed) -> *Box { return move e.first; }
"#;

fn bad(name: &str, body: &str, parts: &[&str]) {
    rejected(name, &format!("{HEAD}{body}"), "E0406", parts);
}

fn good(name: &str, body: &str, expected: &str) {
    runs(name, &format!("{HEAD}{body}"), expected);
}

const DEAD: &str = "points to freed memory";

#[test]
fn parts_taken_out_of_an_object() {
    bad("part_of_argument", "fn main() { let b = first_of(ed(1)); println(b.tag); }", &[DEAD]);
    bad(
        "part_of_popped",
        r#"fn next(v: *Vec<*Ed>) -> *Box { let e = v.pop(); return move e.first; }
         fn main() { let v = new_vec<*Ed>(); v.push(ed(1)); if v.len > 0 { let b = next(v); println(b.tag); } }"#,
        &[DEAD],
    );
    bad(
        "part_given_to_another",
        r#"fn mix(v: *Vec<*Ed>) -> *Ed { let a = v.pop(); let b = v.pop(); a.first = move b.first; return a; }
         fn main() { let v = new_vec<*Ed>(); v.push(ed(1)); v.push(ed(2)); let a = mix(v); println(a.first.tag); }"#,
        &[DEAD],
    );
    bad(
        "part_of_a_part",
        "fn main() { let t = new Two { a: ed(1), b: ed(2) }; t.a.first = move t.b.first; t.b = null; println(t.a.first.tag); }",
        &[DEAD],
    );
    bad(
        "argument_returned_changed",
        r#"fn renew(own e: *Ed) -> *Ed { e.first = mk(9); return e; }
         fn main() { let e = renew(ed(1)); println(e.cur.name); }"#,
        &[DEAD],
    );
    good(
        "whole_part_moves",
        r#"fn main() {
            let e = ed(1); let b = first_of(e); println(b.name);
            let t = new Two { a: ed(1), b: ed(2) }; let a = move t.a; t.a = move t.b; t.b = a; t.a = null; t.b.show(); println(t.b.first.tag);
        }"#,
        "b1\nb1 b1 e1\n",
    );
}

#[test]
fn elements_that_lose_a_part() {
    bad(
        "popped_then_changed",
        r#"fn main() { let v = new_vec<*Ed>(); v.push(ed(1)); if v.len > 0 { let e = v.pop(); e.first = mk(5); println(e.cur.name); } }"#,
        &[DEAD, "'e'"],
    );
    bad(
        "changed_by_function",
        "fn main() { let v = new_vec<*Ed>(); v.push(ed(1)); for e in v { strip(e); println(e.cur.name); } }",
        &[DEAD, "'v'"],
    );
    bad(
        "changed_by_function_value",
        r#"fn each(v: *Vec<*Ed>, f: fn(*Ed) -> void) { for e in v { f(e); } }
         fn main() { let v = new_vec<*Ed>(); v.push(ed(1)); each(v, strip); for e in v { println(e.cur.name); } }"#,
        &[DEAD, "'v'"],
    );
    bad(
        "popped_changed_and_put_back",
        r#"fn turn(v: *Vec<*Ed>) { if v.len > 0 { let e = v.pop(); e.first = null; v.push(e); } }
         fn main() { let v = new_vec<*Ed>(); v.push(ed(1)); turn(v); for e in v { println(e.cur.name); } }"#,
        &[DEAD, "'v'"],
    );
    bad(
        "one_of_two_elements",
        r#"fn main() {
            let v = new_vec<*Ed>(); v.push(ed(1)); v.push(ed(2));
            if v.len > 1 { let a = v.get(0); let b = v.get(1); a.first = mk(7); b.cur = b.first; println(a.cur.name); }
        }"#,
        &[DEAD],
    );
    bad(
        "payload_changed",
        r#"fn main() { let o: Option<*Ed> = Option.Some(ed(3)); match move o { Option.Some(e) => { e.first = mk(8); println(e.cur.name); } Option.None => {} } }"#,
        &[DEAD, "'e'"],
    );
}

#[test]
fn elements_keep_their_own_borrows() {
    good(
        "others_are_removed",
        r#"fn main() {
            let v = new_vec<*Ed>(); for i in 0..5 { v.push(ed(i)); }
            if v.len > 3 { v.pop(); v.set(0, ed(9)); }
            for e in v { e.show(); } println("");
            while v.len > 1 { let e = v.pop(); e.show(); } println(v.len);
            v.clear(); v.push(ed(6)); for e in v { e.show(); println(e.first.tag); }
            let m = new_map<str, *Ed>(); m.insert("a", ed(1)); m.insert("b", ed(2)); m.remove("a"); m.insert("a", ed(3));
            match m.get("b") { Option.Some(e) => { e.show(); println(""); } Option.None => {} }
        }"#,
        "b9 b9 b1 b1 b2 b2 b3 b3 \nb3 b3 b2 b2 b1 b1 1\nb6 b6 e6\nb2 b2 \n",
    );
    good(
        "changed_and_set_again",
        r#"fn main() {
            let v = new_vec<*Ed>(); for i in 0..3 { v.push(ed(i)); }
            for e in v { e.first = mk(7); e.cur = e.first; e.word = e.cur.name; e.show(); } println("");
            if v.len > 1 { v.pop(); v.pop(); } for e in v { e.show(); } println("");
        }"#,
        "b7 b7 b7 b7 b7 b7 \nb7 b7 \n",
    );
    good(
        "parts_of_popped_elements",
        r#"fn next(v: *Vec<*Ed>) -> *Box { let e = v.pop(); return move e.first; }
         fn sizes(v: *Vec<*Ed>) -> int { let n = 0; while v.len > 0 { let b = next(v); n += b.name.len; } return n; }
         fn main() {
            let v = new_vec<*Ed>(); v.push(ed(1)); v.push(ed(2));
            if v.len > 0 { let b = next(v); println(b.name); } for e in v { e.show(); }
            println(sizes(v)); v.push(ed(3)); for e in v { e.show(); } println("");
        }"#,
        "b2\nb1 b1 2\nb3 b3 \n",
    );
    good(
        "filtered",
        r#"fn keep(v: *Vec<*Ed>) {
            let kept = new_vec<*Ed>(); while v.len > 0 { let e = v.pop(); if e.title != "e1" { kept.push(e); } }
            while kept.len > 0 { v.push(kept.pop()); }
         }
         fn main() { let v = new_vec<*Ed>(); for i in 0..3 { v.push(ed(i)); } keep(v); for e in v { e.show(); println(e.first.tag); } }"#,
        "b0 b0 e0\nb2 b2 e2\n",
    );
}

#[test]
fn queues_in_a_container() {
    good(
        "queues_with_a_tail",
        r#"struct N { v: int; own next: *N; prev: *N; }
         struct Q { own head: *N; tail: *N; }
         impl Q {
            fn push(self, v: int) {
                let n = new N { v: v, next: null, prev: null };
                if self.tail == null { self.head = n; self.tail = self.head; } else { n.prev = self.tail; self.tail.next = n; self.tail = self.tail.next; }
            }
            fn pop(self) -> int {
                if self.head == null { return -1; }
                let n = move self.head; self.head = move n.next;
                if self.head == null { self.tail = null; } else { self.head.prev = null; }
                return n.v;
            }
            fn last(self) -> int { if self.tail == null { return -1; } return self.tail.v; }
         }
         fn main() {
            let all = new_vec<*Q>(); for i in 0..3 { all.push(new Q { head: null, tail: null }); }
            for i in 0..9 { if i % 3 < all.len { all.get(i % 3).push(i); } }
            for q in all { print(q.pop(), q.last(), ""); } println("");
            if all.len > 0 { all.pop(); } for q in all { q.push(77); print(q.pop(), q.last(), ""); } println("");
        }"#,
        "0 6 1 7 2 8 \n3 77 4 77 \n",
    );
}
