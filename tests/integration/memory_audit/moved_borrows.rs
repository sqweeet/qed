//! A function moves a plain pointer from one of its arguments to another one.
//! The object at the target borrows from then on what the first one borrowed,
//! and the caller must learn that, whatever else the function releases.

use super::{rejected, runs_unowned};

const HEAD: &str = r#"
struct C { own s: str; }
struct E { t: str; }
struct W { e: *E; }
fn grow(c: *C) { c.s = "new" + "1"; }
fn copy(b: *W, w: *W) { b.e = w.e; }
"#;

/// Name, the functions, and the call that moves the borrow and ends it.
const WAYS: &[(&str, &str, &str)] = &[
    ("before", "fn f(c: *C, b: *W, w: *W) { b.e = w.e; c.s = \"new\" + \"1\"; }", "f(c, b, w);"),
    ("after", "fn f(c: *C, b: *W, w: *W) { c.s = \"new\" + \"1\"; b.e = w.e; }", "f(c, b, w);"),
    ("method", "impl W { fn f(self, w: *W, c: *C) { self.e = w.e; c.s = \"new\" + \"1\"; } }", "b.f(w, c);"),
    ("closure", "", "let f = fn(b: *W, w: *W) { b.e = w.e; c.s = \"new\" + \"1\"; }; f(b, w);"),
    ("pointer", "fn f(c: *C, b: *W, e: *E) { b.e = e; c.s = \"new\" + \"1\"; }", "f(c, b, w.e);"),
    ("helpers", "fn f(c: *C, b: *W, w: *W) { copy(b, w); grow(c); }", "f(c, b, w);"),
    ("local", "fn f(c: *C, b: *W, w: *W) { let e = w.e; grow(c); b.e = e; }", "f(c, b, w);"),
    ("branch", "fn f(c: *C, b: *W, w: *W) { if c.s != \"\" { b.e = w.e; } grow(c); }", "f(c, b, w);"),
    ("loop", "fn f(c: *C, b: *W, w: *W) { for i in 0..2 { b.e = w.e; grow(c); } }", "f(c, b, w);"),
    ("swap", "fn f(a: *W, b: *W) { (a.e, b.e) = (b.e, a.e); }", "f(b, w); grow(c);"),
    ("swap_flipped", "fn f(a: *W, b: *W) { (a.e, b.e) = (b.e, a.e); }", "f(w, b); grow(c);"),
    ("swap_let", "fn f(a: *W, b: *W) { let t = a.e; a.e = b.e; b.e = t; }", "f(b, w); grow(c);"),
    ("swap_within", "fn f(c: *C, a: *W, b: *W) { (a.e, b.e) = (b.e, a.e); grow(c); }", "f(c, b, w);"),
    ("swap_nested", "fn g(a: *W, b: *W) { (a.e, b.e) = (b.e, a.e); }\nfn f(a: *W, b: *W) { g(a, b); }", "f(b, w); grow(c);"),
    ("swap_method", "impl W { fn f(self, o: *W) { (self.e, o.e) = (o.e, self.e); } }", "b.f(w); grow(c);"),
    ("swap_here", "", "(b.e, w.e) = (w.e, b.e); grow(c);"),
    ("tuple", "fn f(a: *W, b: *W) { let (x, n) = (b.e, 1); a.e = x; }", "f(b, w); grow(c);"),
];

fn main_with(functions: &str, call: &str, tail: &str) -> String {
    format!(
        "{HEAD}{functions}\nfn main() {{\n    let c = new C {{ s: f\"c{{0}}\" }};\n    \
         let w = new W {{ e: new E {{ t: c.s }} }};\n    let b = new W {{ e: new E {{ t: \"z\" }} }};\n    \
         {call}\n    {tail}\n}}\n"
    )
}

#[test]
fn a_moved_borrow_ends_with_its_owner() {
    for (name, functions, call) in WAYS {
        let source = main_with(functions, call, "println(b.e.t);");
        rejected(&format!("moved_borrow_{name}"), &source, "E0406", &["points to freed memory"]);
    }
}

#[test]
fn a_moved_borrow_in_a_new_object_ends_with_its_owner() {
    let make = "fn f(c: *C, w: *W) -> *W { let r = new W { e: w.e }; grow(c); return r; }";
    let source = main_with(make, "let r = f(c, w);", "println(r.e.t);");
    rejected("moved_borrow_result", &source, "E0406", &["points to freed memory"]);
}

#[test]
fn a_field_that_got_a_new_value_borrows_nothing() {
    let functions = "fn f(a: *W, b: *W) { (a.e, b.e) = (b.e, a.e); a.e = new E { t: \"ok\" }; }";
    let source = main_with(functions, "f(b, w); grow(c);", "println(b.e.t);");
    runs_unowned("moved_borrow_replaced", &source, "ok\n");
}

#[test]
fn a_moved_pointer_without_a_dead_borrow_can_be_read() {
    for (name, functions, call) in WAYS {
        let source = main_with(functions, call, "println(b.e.t);").replace("new E { t: c.s }", "new E { t: \"w\" }");
        runs_unowned(&format!("moved_borrow_free_{name}"), &source, "w\n");
    }
}
