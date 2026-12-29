//! Arguments and objects that turn out to be the same, or parts of each other.

use super::{rejected, runs};

const HEAD: &str = r#"
import std/vec { Vec, new_vec };
struct Box { own name: str; own child: *Box; peer: *Box; tag: str; }
struct View { s: str; b: *Box; }
struct Deep { v: View; n: int; }
fn mk(n: int) -> *Box { return new Box { name: f"b{n}", child: null, peer: null, tag: "t" }; }
fn link(a: *Box, b: *Box) { a.peer = b; }
fn note(a: *Box, t: str) { a.tag = t; }
"#;

fn bad(name: &str, body: &str, parts: &[&str]) {
    rejected(name, &format!("{HEAD}{body}"), "E0406", parts);
}

fn good(name: &str, body: &str, expected: &str) {
    runs(name, &format!("{HEAD}{body}"), expected);
}

#[test]
fn one_object_passed_twice() {
    bad(
        "same_argument_twice",
        r#"fn f(a: *Box, b: *Box) { let p = a.name; b.name = "new"; println(p); }
         fn main() { let x = mk(3); f(x, x); }"#,
        &["'f' may release 'x'", "'x'"],
    );
    bad(
        "same_vec_twice",
        r#"fn f(a: *Vec<str>, b: *Vec<str>) { if a.len > 0 { let s = a.get(0); b.clear(); println(s); } }
         fn main() { let v = new_vec<str>(); v.push("a"); f(v, v); }"#,
        &["'f' may release 'v'"],
    );
    bad(
        "through_two_calls",
        r#"fn f(a: *Box, b: *Box) { let p = a.name; b.name = "new"; println(p); }
         fn g(a: *Box, b: *Box) { f(a, b); }
         fn main() { let x = mk(3); g(x, x); }"#,
        &["'g' may release 'x'"],
    );
    bad(
        "through_function_value",
        r#"fn f(a: *Box, b: *Box) { let p = a.name; b.name = "new"; println(p); }
         fn run(h: fn(*Box, *Box) -> void, x: *Box) { h(x, x); }
         fn main() { run(f, mk(3)); }"#,
        &["may release 'x'"],
    );
    bad(
        "stored_through_the_other_name",
        r#"fn f(a: *Box, b: *Box, c: *Box) { a.tag = "q"; b.tag = c.name; c.name = "zz"; println(a.tag); }
         fn main() { let a = mk(1); let c = mk(2); f(a, a, c); }"#,
        &["points to freed memory", "'c'"],
    );
    good(
        "two_objects",
        r#"fn f(a: *Box, b: *Box) { let p = a.name; b.name = "new"; println(p); }
         fn same(a: *Box, b: *Box) -> bool { return a.name == b.name; }
         fn copy(a: *Box, b: *Box) { b.name = a.name; }
         fn main() { let x = mk(3); let y = mk(4); f(x, y); println(y.name, same(x, x)); copy(x, x); println(x.name); }"#,
        "b3\nnew true\nb3\n",
    );
}

#[test]
fn an_object_and_its_part() {
    bad(
        "parent_and_child",
        r#"fn f(a: *Box, b: *Box) { a.child = null; println(b.name); }
         fn main() { let x = mk(3); x.child = mk(4); f(x, x.child); }"#,
        &["'f' may release 'x.child'", "'x'"],
    );
    bad(
        "object_is_its_own_peer",
        r#"fn f(a: *Box) { let q = a.peer.name; a.name = "x"; println(q); }
         fn main() { let x = mk(3); x.peer = x; f(x); }"#,
        &["'f' may release 'x'"],
    );
    bad(
        "value_struct_and_its_source",
        r#"fn f(d: Deep, a: *Box) { a.name = "zz"; println(d.v.s); }
         fn main() { let a = mk(1); f(Deep { v: View { s: a.name, b: null }, n: 1 }, a); }"#,
        &["'f' may release"],
    );
    bad(
        "owned_argument_and_its_source",
        r#"fn eat(own a: *Box, b: *Box) { b.name = "z"; println(a.tag); }
         fn main() { let b = mk(2); let a = mk(1); note(a, b.name); eat(a, b); }"#,
        &["'eat' may release 'a'"],
    );
    good(
        "argument_is_not_used_after_the_release",
        r#"impl Box { fn rename(self, t: str) { self.name = t; } }
         fn main() { let a = mk(1); a.rename(a.name); a.rename(a.name + "!"); println(a.name); }"#,
        "b1!\n",
    );
}

#[test]
fn an_object_that_reaches_its_owner() {
    let tree = r#"
struct T { own kids: *Vec<*T>; up: *T; own name: str; }
fn t(n: int, up: *T) -> *T { return new T { kids: new_vec<*T>(), up: up, name: f"t{n}" }; }
"#;
    let run = "fn main() { let r = t(1, null); r.kids.push(t(2, r)); if r.kids.len > 0 { r.kids.get(0).visit(); } println(r.name, r.kids.len); }";
    bad(
        "method_frees_its_own_object",
        &format!("{tree}impl T {{ fn visit(self) {{ if self.up != null {{ self.up.kids.clear(); }} println(self.name); }} }}\n{run}"),
        &["'T.visit' may release this value and use it after that", "'r'", "do not use `self` after the release"],
    );
    bad(
        "through_another_method",
        &format!("{tree}impl T {{ fn wipe(self) {{ if self.up != null {{ self.up.kids.clear(); }} }} fn visit(self) {{ self.wipe(); println(self.name); }} }}\n{run}"),
        &["'T.visit' may release this value", "'r'"],
    );
    good(
        "owner_grows",
        &format!("{tree}impl T {{ fn visit(self) {{ if self.up != null {{ self.up.kids.push(t(3, self.up)); println(self.up.kids.len); }} println(self.name); }} }}\n{run}"),
        "2\nt2\nt1 2\n",
    );
    good(
        "release_is_the_last_step",
        &format!("{tree}impl T {{ fn visit(self) {{ println(self.name); if self.up != null {{ self.up.kids.clear(); }} }} }}\n{run}"),
        "t2\nt1 0\n",
    );
}
