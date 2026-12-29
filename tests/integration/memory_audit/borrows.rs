//! Borrowed values must not be used after their owner is gone.

use super::{rejected, runs};

const USER: &str = r#"
import std/vec { Vec, new_vec };
struct User { own name: str; age: int; }
fn user(i: int) -> *User { return new User { name: f"user-{i}-with-a-long-name", age: i }; }
"#;

fn bad(name: &str, body: &str, parts: &[&str]) {
    rejected(name, &format!("{USER}{body}"), "E0406", parts);
}

fn good(name: &str, body: &str, expected: &str) {
    runs(name, &format!("{USER}{body}"), expected);
}

#[test]
fn fields_die_with_their_object() {
    bad(
        "return_field",
        "fn name_of(i: int) -> str { let u = user(i); return u.name; }
         fn main() { println(name_of(7)); }",
        &["local 'u'", "freed when the function returns"],
    );
    bad(
        "field_replaced",
        r#"fn main() { let u = user(1); let n = u.name; u.name = f"other-{2}"; println(n); }"#,
        &["'n' points to freed memory", "'u'"],
    );
    bad(
        "field_scope",
        r#"fn main() { let best = ""; for i in 0..3 { let u = user(i); if u.age == 1 { best = u.name; } } println(best); }"#,
        &["'best' points to freed memory", "'u' went out of scope"],
    );
    bad(
        "field_of_freed",
        "struct Buf { data: int[]; }
         fn main() { let b = new Buf { data: [1, 2] }; let p = b.data; free(b); println(p[0]); }",
        &["'p' points to freed memory", "'b' was freed"],
    );
    good(
        "field_of_temporary",
        r#"fn main() { println(user(3).name); let n = f"{user(4).name}!"; println(n); println(user(5).age); }"#,
        "user-3-with-a-long-name\nuser-4-with-a-long-name!\n5\n",
    );
}

#[test]
fn fields_die_one_by_one() {
    let head = "struct N { n: int; own next: *N; own s: str; }
         fn mk(i: int) -> *N { return new N { n: i, next: null, s: f\"n{i}\" }; }
         fn last(n: *N) -> str { let at = n; while at.next != null { at = at.next; } return at.s; }
         ";
    good(
        "other_field_replaced",
        &format!("{head}{}", r#"fn main() {
             let a = mk(1); let s = a.s; a.next = mk(2); println(s);
             let b = a.next; a.s = "new"; println(b.s, a.s);
             let gone = move a.next; println(gone.s, a.s);
         }"#),
        "n1\nn2 new\nn2 new\n",
    );
    for (name, change) in [("same_field_replaced", "a.next = null;"), ("maybe_same_field_replaced", "a.s = \"k\";")] {
        bad(
            name,
            &format!("{head}fn main() {{ let a = mk(1); a.next = mk(2); let c = last(a); {change} println(c); }}"),
            &["'c' points to freed memory", "may release this part of 'a'"],
        );
    }
}

#[test]
fn elements_die_with_their_container() {
    bad(
        "vec_in_field",
        "struct Db { own users: *Vec<*User>; }
         fn main() {
             let db = new Db { users: new_vec<*User>() };
             db.users.push(user(1));
             if db.users.len > 0 { let u = db.users.get(0); db.users.clear(); println(u.age); }
         }",
        &["'u' points to freed memory", "'db'"],
    );
    bad(
        "loop_variable",
        "fn main() {
             let v = new_vec<*User>(); v.push(user(1));
             let best: *User = null;
             for u in v { best = u; }
             v.clear();
             if best != null { println(best.age); }
         }",
        &["'best' points to freed memory", "'v'"],
    );
    bad(
        "nested_vec",
        "fn main() {
             let rows = new_vec<*Vec<str>>(); let row = new_vec<str>(); row.push(\"cell\"); rows.push(row);
             if rows.len > 0 { let r = rows.get(0); if r.len > 0 { let c = r.get(0); r.clear(); println(c); } }
         }",
        &["'c' points to freed memory", "'rows'"],
    );
    bad(
        "loop_over_changed_vec",
        "struct Db { own users: *Vec<*User>; }
         fn main() {
             let db = new Db { users: new_vec<*User>() };
             db.users.push(user(1)); db.users.push(user(2));
             for u in db.users { if u.age == 1 { db.users.clear(); } println(u.age); }
         }",
        &["'u' points to freed memory"],
    );
    good(
        "longest",
        "fn main() {
             let v = new_vec<*User>();
             for i in 0..4 { v.push(user((i * 7) % 5)); }
             let best: *User = null;
             for u in v { if best == null || u.age > best.age { best = u; } }
             if best != null { println(best.name); }
             for u in v { u.age += 1; }
             if v.len > 0 { let first = v.get(0); println(first.age); v.push(user(9)); }
             println(v.len);
         }",
        "user-4-with-a-long-name\n1\n5\n",
    );
}

#[test]
fn borrows_kept_in_objects_are_followed() {
    bad(
        "method_keeps_argument",
        r#"struct Log { last: str; n: int; }
         impl Log { fn note(self, s: str) { self.last = s; self.n += 1; } }
         fn main() { let log = new Log { last: "", n: 0 }; for i in 0..3 { log.note(f"event-{i}"); } println(log.last); }"#,
        &["the value stored here points to freed memory", "a temporary value went out of scope"],
    );
    bad(
        "node_linked_by_function",
        "struct Node { v: int; next: *Node; }
         fn link(a: *Node, b: *Node) { a.next = b; }
         fn main() {
             let a = new Node { v: 1, next: null };
             if a.v == 1 { let b = new Node { v: 2, next: null }; link(a, b); }
             if a.next != null { println(a.next.v); }
         }",
        &["points to freed memory", "'b' went out of scope"],
    );
    bad(
        "value_struct",
        r#"struct View { s: str; n: int; }
         fn view(s: str) -> View { return View { s: s, n: s.len }; }
         fn main() { let v = View { s: "", n: 0 }; for i in 0..2 { let t = f"text-{i}"; v = view(t); } println(v.s); }"#,
        &["'v' points to freed memory", "'t' went out of scope"],
    );
    bad(
        "back_pointer",
        "struct G { n: int; parent: *Vec<*G>; }
         impl G { fn kill(self) { self.parent.clear(); } }
         fn add(v: *Vec<*G>, n: int) { v.push(new G { n: n, parent: v }); }
         fn main() { let v = new_vec<*G>(); add(v, 41); if v.len > 0 { let g = v.get(0); g.kill(); println(g.n); } }",
        &["'g' points to freed memory", "'v'"],
    );
    good(
        "borrowed_field_in_scope",
        r#"struct Tok { text: str; kind: int; }
         fn tok(s: str, i: int) -> *Tok { return new Tok { text: s, kind: i }; }
         fn main() { let src = f"let x = {1}"; let t = tok(src, 1); println(t.text); println(src); }"#,
        "let x = 1\nlet x = 1\n",
    );
}

#[test]
fn borrowed_values_cannot_get_a_second_owner() {
    bad(
        "element_into_vec",
        "fn main() { let a = new_vec<*User>(); let b = new_vec<*User>(); a.push(user(1)); if a.len > 0 { let u = a.get(0); b.push(u); } println(b.len); }",
        &["'u' is borrowed from 'a'", "'Vec.push'", "takes ownership"],
    );
    bad(
        "element_twice",
        "fn main() { let v = new_vec<*User>(); v.push(user(1)); v.push(user(2)); if v.len > 1 { v.set(0, v.get(1)); } println(v.len); }",
        &["borrowed from 'v'", "'Vec.set'"],
    );
    bad(
        "field_into_field",
        "struct Pair { own a: *User; own b: *User; }
         fn main() { let p = new Pair { a: user(1), b: null }; p.b = p.a; println(p.b.age); }",
        &["'p.a' is borrowed from 'p'", "move p.a"],
    );
    good(
        "strings_are_copied",
        r#"fn rename(a: *User, b: *User) { a.name = b.name; }
         fn main(argc: int, argv: *str) {
             let a = user(1);
             let b = new User { name: a.name, age: 2 };
             rename(a, b);
             println(a.name, b.name);
             a.name = argv[0];
             println(a.name.len > 0);
             let v = new_vec<str>(); let w = new_vec<str>();
             v.push(b.name); v.push("literal");
             if v.len > 1 { w.push(v.get(0)); v.set(0, v.get(1)); println(v.get(0), v.get(1)); }
             for s in w { println(s); }
         }"#,
        "user-1-with-a-long-name user-1-with-a-long-name\ntrue\nliteral literal\nuser-1-with-a-long-name\n",
    );
}
