//! Objects that a function moves from one argument to another: the borrows
//! inside them arrive in the new owner.

use super::{rejected, runs};

const HEAD: &str = r#"
import std/map { Map, new_map };
import std/option { Option };
import std/vec { Vec, new_vec };
struct Box { own name: str; own child: *Box; tag: str; }
struct Out { list: *Vec<*Box>; own mine: *Vec<*Box>; }
struct Pool { own idle: *Vec<*Box>; own busy: *Vec<*Box>; }
fn mk(n: int) -> *Box { return new Box { name: f"b{n}", child: null, tag: "t" }; }
fn tagged(n: int, tag: str) -> *Box { let b = mk(n); b.tag = tag; return b; }
fn one(n: int, tag: str) -> *Vec<*Box> { let v = new_vec<*Box>(); v.push(tagged(n, tag)); return v; }
fn shift(v: *Vec<*Box>, w: *Vec<*Box>) { while v.len > 0 { w.push(v.pop()); } }
fn show(v: *Vec<*Box>) { for b in v { println(b.name, b.tag); } }
impl Out { fn send(self) { while self.mine.len > 0 { self.list.push(self.mine.pop()); } } }
impl Pool {
    fn start(self) { if self.idle.len > 0 { self.busy.push(self.idle.pop()); } }
    fn stop(self) { while self.busy.len > 0 { self.idle.push(self.busy.pop()); } }
}
"#;

fn bad(name: &str, body: &str, parts: &[&str]) {
    rejected(name, &format!("{HEAD}{body}"), "E0406", parts);
}

fn good(name: &str, body: &str, expected: &str) {
    runs(name, &format!("{HEAD}{body}"), expected);
}

const DEAD: &str = "points to freed memory";

#[test]
fn borrows_arrive_in_another_argument() {
    bad(
        "shifted",
        r#"fn main() { let x = mk(5); let w = new_vec<*Box>(); let v = one(1, x.name); shift(v, w); x.name = "q"; show(w); }"#,
        &[DEAD, "'w'", "'x'"],
    );
    bad(
        "shifted_through_a_function_value",
        r#"fn run(f: fn(*Vec<*Box>, *Vec<*Box>) -> void, v: *Vec<*Box>, w: *Vec<*Box>) { f(v, w); }
         fn main() { let x = mk(5); let w = new_vec<*Box>(); let v = one(1, x.name); run(shift, v, w); x.name = "q"; show(w); }"#,
        &[DEAD, "'w'", "'x'"],
    );
    bad(
        "shifted_by_recursion",
        r#"fn back(v: *Vec<*Box>, w: *Vec<*Box>, n: int) { if n > 0 && v.len > 0 { w.push(v.pop()); back(w, v, n - 1); } }
         fn main() { let x = mk(5); let w = new_vec<*Box>(); let v = one(1, x.name); back(v, w, 3); x.name = "q"; show(w); }"#,
        &[DEAD, "'w'", "'x'"],
    );
    bad(
        "field_to_field",
        r#"fn give(a: *Box, b: *Box) { b.child = move a.child; }
         fn main() { let a = mk(1); let b = mk(2); a.child = tagged(3, a.name); give(a, b); a.name = "q"; println(b.child.tag); }"#,
        &[DEAD, "'a'"],
    );
    bad(
        "into_a_map",
        r#"fn stash(v: *Vec<*Box>, m: *Map<str, *Box>) { if v.len > 0 { m.insert("k", v.pop()); } }
         fn main() {
            let x = mk(5); let m = new_map<str, *Box>(); let v = one(1, x.name); stash(v, m); x.name = "q";
            match m.get("k") { Option.Some(b) => { println(b.tag); } Option.None => {} }
         }"#,
        &[DEAD, "'x'"],
    );
    bad(
        "between_fields_of_one_object",
        r#"fn main() { let x = mk(5); let p = new Pool { idle: one(1, x.name), busy: new_vec<*Box>() }; p.start(); x.name = "q"; show(p.busy); }"#,
        &[DEAD, "'x'"],
    );
    bad(
        "through_a_plain_pointer",
        r#"fn main() { let x = mk(5); let all = new_vec<*Box>(); let o = new Out { list: all, mine: one(1, x.name) }; o.send(); x.name = "q"; show(all); }"#,
        &[DEAD, "'all'", "'x'"],
    );
}

#[test]
fn moved_objects_stay_usable() {
    good(
        "pool",
        r#"fn main() {
            let x = mk(5); let p = new Pool { idle: new_vec<*Box>(), busy: new_vec<*Box>() };
            for i in 0..3 { p.idle.push(tagged(i, x.name)); } p.start(); p.start(); show(p.busy); p.stop(); println(p.idle.len); show(p.idle);
        }"#,
        "b2 b5\nb1 b5\n3\nb0 b5\nb1 b5\nb2 b5\n",
    );
    good(
        "sender_is_gone",
        r#"fn main() {
            let x = mk(5); let all = new_vec<*Box>();
            { let o = new Out { list: all, mine: one(1, x.name) }; o.send(); o.list.push(tagged(2, x.name)); }
            show(all);
        }"#,
        "b1 b5\nb2 b5\n",
    );
    good(
        "tag_is_set_again",
        r#"fn main() { let x = mk(5); let w = new_vec<*Box>(); let v = one(1, "lit"); shift(v, w); x.name = "q"; show(w); println(x.name); }"#,
        "b1 lit\nq\n",
    );
    good(
        "given_after_a_branch",
        r#"fn put(v: *Vec<*Box>, own b: *Box) { if v.len > 1 { v.clear(); } b.tag = "z"; v.push(b); }
         fn put_borrowed(v: *Vec<*Box>, b: *Box) { if v.len > 1 { v.clear(); } b.tag = "z"; v.push(b); }
         fn main() { let v = new_vec<*Box>(); put(v, mk(1)); put_borrowed(v, mk(2)); put(v, mk(3)); show(v); }"#,
        "b3 z\n",
    );
}

#[test]
fn objects_behind_a_plain_field() {
    good(
        "borrow_stored_through_a_plain_field",
        r#"struct At { box: *Box; list: *Vec<*Box>; }
         fn main() {
            let x = mk(5); let b = mk(1); let v = new_vec<*Box>(); let at = new At { box: b, list: v };
            at.box.tag = x.name; at.box.child = tagged(2, x.name); at.list.push(tagged(3, x.name));
            println(b.tag, b.child.tag); show(v);
        }"#,
        "b5 b5\nb3 b5\n",
    );
    bad(
        "borrow_dies_before_the_list",
        r#"fn main() {
            let o = new Out { list: null, mine: null }; { let v = new_vec<*Box>(); o.list = v; }
            { let x = mk(5); o.list.push(tagged(1, x.name)); } show(o.list);
        }"#,
        &["its owner 'v' went out of scope"],
    );
}

/// A container written by hand: its buffer is a plain `own data: *T`.
const BAG: &str = r#"struct Bag<T> { own data: *T; len: int; }
    fn bag<T>() -> *Bag<T> { return new Bag<T> { data: new T[4], len: 1 }; }
"#;

#[test]
fn borrows_arrive_in_the_cell_of_a_buffer() {
    let programs = [
        (
            "cell_local",
            "fn main() { let b = bag<*Box>(); { let x = mk(1); let c = tagged(2, x.name); b.data[0] = c; } println(b.data[0].tag); }",
            DEAD,
        ),
        (
            "cell_new",
            "fn main() { let b = bag<*Box>(); { let x = mk(1); b.data[0] = tagged(2, x.name); } println(b.data[0].tag); }",
            DEAD,
        ),
        (
            "cell_in_a_function",
            "fn put(b: *Bag<*Box>, x: *Box) { b.data[0] = tagged(2, x.name); }
             fn main() { let b = bag<*Box>(); { let x = mk(1); put(b, x); } println(b.data[0].tag); }",
            DEAD,
        ),
        (
            "cell_changed",
            r#"fn main() { let x = mk(1); let b = bag<*Box>(); b.data[0] = tagged(2, x.name); x.name = "n"; println(b.data[0].tag); }"#,
            DEAD,
        ),
        (
            "cell_of_vec",
            "fn main() { let v = one(1, \"\"); { let x = mk(5); v.data[0] = tagged(2, x.name); } show(v); }",
            DEAD,
        ),
    ];
    for (name, body, expected) in programs {
        bad(name, &format!("{BAG}{body}"), &[expected]);
    }
}
