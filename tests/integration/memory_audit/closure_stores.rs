//! A closure that is passed on stores a borrow in an object that it captured.
//! The caller knows this object and may change it after the call.

use super::{rejected, runs};

const HEAD: &str = r#"
import std/vec { Vec, new_vec };
struct A { v: int; }
struct B { own a: *A; p: *A; }
struct S { own name: str; view: str; }
struct Keeper { own b: *B; own f: closure(int) -> void; }
struct Call { f: closure(int) -> void; }
fn mk(v: int) -> *B { return new B { a: new A { v: v }, p: null }; }
fn nop(i: int) { }
fn once(f: closure(int) -> void) { f(1); }
fn twice(f: closure(int) -> void) { once(f); once(f); }
fn may(f: closure(int) -> void, go: bool) { if go { f(1); } }
fn keep(own f: closure(int) -> void) { f(1); }
fn with<T>(x: T, f: closure(T) -> void) { f(x); }
impl B { fn aim(self) { self.p = self.a; } }
"#;

/// `body` is the main function. It reads `b.p` after its target was freed.
fn bad(name: &str, body: &str) {
    rejected(name, &format!("{HEAD}fn main() {{ {body} }}"), "E0406", &["points to freed memory"]);
}

fn good(name: &str, body: &str, expected: &str) {
    runs(name, &format!("{HEAD}fn main() {{ {body} }}"), expected);
}

const END: &str = "b.a = null; println(b.p.v);";

#[test]
fn passed_closures_store_borrows() {
    for (name, call) in [
        ("each", "[1].each(fn(i: int) { b.p = b.a; });"),
        ("each_if", "[1].each(fn(i: int) { if i > 0 { b.p = b.a; } });"),
        ("each_method", "[1].each(fn(i: int) { b.aim(); });"),
        ("each_nested", "[1].each(fn(i: int) { [2].each(fn(j: int) { b.p = b.a; }); });"),
        ("each_borrow", "let q = b.a; [1].each(fn(i: int) { b.p = q; });"),
        ("map", "let r = [1].map(fn(i: int) -> int { b.p = b.a; return i; });"),
        ("filter", "let r = [1].filter(fn(i: int) -> bool { b.p = b.a; return true; });"),
        ("fold", "let r = [1].fold(0, fn(s: int, i: int) -> int { b.p = b.a; return s; });"),
        ("any", "let r = [1].any(fn(i: int) -> bool { b.p = b.a; return true; });"),
        ("own_function", "twice(fn(i: int) { b.p = b.a; });"),
        ("maybe", "may(fn(i: int) { b.p = b.a; }, true);"),
        ("owned", "keep(fn(i: int) { b.p = b.a; });"),
        ("generic", "with(\"x\", fn(s: str) { b.p = b.a; });"),
        ("variable", "let f = fn(i: int) { b.p = b.a; }; [1].each(f);"),
        ("field", "let h = new Call { f: fn(i: int) { b.p = b.a; } }; h.f(1);"),
        ("list", "let fs = [fn(i: int) { b.p = b.a; }]; fs[0](1);"),
    ] {
        bad(&format!("closure_store_{name}"), &format!("let b = mk(1); {call} {END}"));
    }
}

#[test]
fn the_freed_target_is_found_in_every_owner() {
    bad("closure_store_vec", &format!("let v = new_vec<*B>(); v.push(mk(1)); let b = v.get(0); [1].each(fn(i: int) {{ b.p = b.a; }}); {END}"));
    bad(
        "closure_store_two",
        "let v = new_vec<*B>(); v.push(mk(1)); v.push(mk(2)); let b = v.get(0); let c = v.get(1);
         [1].each(fn(i: int) { b.p = c.a; }); c.a = null; println(b.p.v);",
    );
    bad("closure_store_other", "let b = mk(1); let f = fn(i: int) { b.p = b.a; }; let g = fn(i: int) { b.a = null; }; once(f); once(g); println(b.p.v);");
    bad("closure_store_text", "let s = new S { name: f\"n{1}\", view: \"\" }; [1].each(fn(i: int) { s.view = s.name; }); s.name = f\"m{2}\"; println(s.view);");
    bad("closure_store_defer", "let b = mk(1); defer println(b.p.v); [1].each(fn(i: int) { b.p = b.a; }); b.a = null;");
}

/// The closure is a part of the object that it changes.
#[test]
fn an_object_owns_the_closure_that_changes_it() {
    bad("closure_store_self", "let h = new Keeper { b: mk(1), f: nop }; h.f = fn(i: int) { h.b.p = h.b.a; }; h.f(1); h.b.a = null; println(h.b.p.v);");
    bad(
        "closure_store_self_passed",
        "let h = new Keeper { b: mk(1), f: nop }; let b = h.b; h.f = fn(i: int) { b.p = b.a; }; once(h.f); h.b.a = null; println(h.b.p.v);",
    );
}

#[test]
fn passed_closures_without_a_dead_borrow_stay_valid() {
    good("closure_store_read", "let b = mk(1); [1].each(fn(i: int) { b.p = b.a; }); println(b.p.v);", "1\n");
    good("closure_store_renewed", "let b = mk(1); [2, 3].each(fn(i: int) { b.a = new A { v: i }; b.p = b.a; }); println(b.p.v);", "3\n");
    good("closure_store_unrelated", "let b = mk(1); let c = mk(2); [1].each(fn(i: int) { b.p = b.a; }); c.a = null; println(b.p.v);", "1\n");
    good("closure_store_unread", "let b = mk(1); [1].each(fn(i: int) { b.p = b.a; }); println(b.p.v); b.a = null; b.p = null;", "1\n");
    good(
        "closure_reads_and_counts",
        "let b = mk(4); let n = 0; let v = new_vec<int>();
         [1, 2].each(fn(i: int) { n += i * b.a.v; v.push(b.a.v); }); b.a = null; println(n, v.len);",
        "12 2\n",
    );
    good("closure_stores_numbers", "let b = mk(1); b.p = b.a; [5].each(fn(i: int) { b.a.v = i; }); println(b.p.v);", "5\n");
    good("closure_stores_owners", "let b = mk(1); [5].each(fn(i: int) { b.a = new A { v: i }; }); println(b.a.v);", "5\n");
    good(
        "closure_store_elements",
        "let v = new_vec<*B>(); v.push(mk(1)); v.each(fn(b: *B) { b.p = b.a; }); v.push(mk(2)); for b in v { println(b.p == null); }",
        "false\ntrue\n",
    );
}
