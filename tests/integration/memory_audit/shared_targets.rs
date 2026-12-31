//! Two pointers lead to one object without an owner, and what it borrows
//! changes through one of them.

use super::{rejected, runs_unowned};

const HEAD: &str = r#"
struct C { own s: str; }
struct E { t: str; n: *E; }
struct W { e: *E; f: *E; }
fn grow(c: *C) { c.s = c.s + "1"; }
fn hole() -> *E { return new E { t: "h", n: null }; }
fn none() -> *W { return new W { e: null, f: null }; }
fn link(w: *W) { w.e.n = w.f; }
fn text(e: *E, s: str) { e.t = s; }
fn node(e: *E) -> *E { let w = none(); w.e = new E { t: "q", n: e }; return w.e; }
fn list(c: *C) -> *E { let w = none(); for i in 0..3 { w.e = new E { t: c.s, n: w.e }; } return w.e; }
"#;

/// A variable of the module may lead to every `E`.
const GLOBAL: &str = "let g: *W = new W { e: null, f: null };\n";

fn refused(name: &str, body: &str) {
    let global = if body.contains("g.") { GLOBAL } else { "" };
    let source = format!("{HEAD}{global}fn main() {{ let c = new C {{ s: f\"c{{0}}\" }}; {body} }}\n");
    rejected(&format!("shared_{name}"), &source, "E0406", &[]);
}

#[test]
fn a_shared_object_gets_its_borrow_later() {
    refused("later", "let w = new W { e: hole(), f: new E { t: c.s, n: null } }; let b = new W { e: w.e, f: null }; w.e.n = w.f; grow(c); println(b.e.n.t);");
    refused("later_text", "let w = new W { e: hole(), f: null }; let b = new W { e: w.e, f: null }; w.e.t = c.s; grow(c); println(b.e.t);");
    refused("later_callee", "let w = new W { e: hole(), f: new E { t: c.s, n: null } }; let b = new W { e: w.e, f: null }; link(w); grow(c); println(b.e.n.t);");
    refused("later_module", "let w = new W { e: hole(), f: new E { t: c.s, n: null } }; g.e = w.e; w.e.n = w.f; grow(c); println(g.e.n.t);");
}

/// Only one of the objects that a pointer may lead to is safe to store in.
#[test]
fn every_possible_target_counts() {
    let start = "let w = new W { e: hole(), f: null }; let b = new W { e: w.e, f: null }; let e = hole();";
    refused("either", &format!("{start} let k = if c.s.len > 0 {{ w.e }} else {{ e }}; k.t = c.s; grow(c); println(b.e.t);"));
    refused("either_assigned", &format!("{start} let k = e; if c.s.len > 0 {{ k = w.e; }} k.t = c.s; grow(c); println(b.e.t);"));
}

/// A pointer borrows through something that is behind it, not itself.
#[test]
fn what_is_loaded_from_a_pointer_keeps_its_borrows() {
    refused("behind_list", "let h = list(c); let k = h.n; grow(c); println(k.t);");
    refused("behind_list_deep", "let h = list(c); let k = h.n.n; grow(c); println(k.t);");
    refused("behind_call", "let q = new E { t: c.s, n: null }; let h = node(q); let k = h.n; grow(c); println(k.t);");
    refused("behind_closure", "let h = list(c); let f = fn() -> *E { return h.n; }; let k = f(); grow(c); println(k.t);");
}

/// The borrow has ended before the object goes where others can find it.
#[test]
fn an_object_with_a_dead_borrow_goes_nowhere() {
    let start = "let e = new E { t: c.s, n: null };";
    refused("dead_module", &format!("{start} g.e = hole(); grow(c); g.e.n = e; println(g.e.n.t);"));
    refused("dead_shared", &format!("{start} let w = none(); w.e = hole(); g.e = w.e; grow(c); w.e.n = e; println(g.e.n.t);"));
    refused("dead_field", &format!("{start} let w = none(); w.e = hole(); grow(c); w.e.n = e; println(w.e.n.t);"));
    let callee = format!("{HEAD}fn late(w: *W, c: *C) {{ {start} grow(c); w.e = e; }}\nfn main() {{ let c = new C {{ s: f\"c{{0}}\" }}; let w = none(); late(w, c); println(w.e.t); }}\n");
    rejected("shared_dead_parameter", &callee, "E0406", &[]);
}

/// Nothing is released here. GUIDE.md names this form as a known limit; the way
/// out is in the next test: first the borrow, then the second pointer.
#[test]
fn a_borrow_after_sharing_is_refused_even_if_nothing_is_released() {
    refused("limit", "let w = new W { e: hole(), f: null }; let b = new W { e: w.e, f: null }; w.e.t = c.s; println(b.e.t);");
}

#[test]
fn valid_programs_share_objects() {
    let source = format!(
        r#"{HEAD}
import std.vec {{ new_vec }};
struct N {{ v: int; own next: *N; prev: *N; }}
struct Q {{ own head: *N; tail: *N; }}
impl Q {{
    fn push(self, v: int) {{
        let n = new N {{ v: v, next: null, prev: null }};
        if self.tail == null {{ self.head = n; self.tail = self.head; }} else {{ n.prev = self.tail; self.tail.next = n; self.tail = self.tail.next; }}
    }}
}}
fn queues() {{
    let all = new_vec<*Q>();
    for i in 0..2 {{ all.push(new Q {{ head: null, tail: null }}); }}
    for i in 0..6 {{ if i % 2 < all.len {{ all.get(i % 2).push(i); }} }}
    for q in all {{ if q.tail != null {{ println(q.tail.v); }} }}
}}
fn main() {{
    let c = new C {{ s: f"c{{0}}" }};
    let w = new W {{ e: hole(), f: new E {{ t: c.s, n: null }} }};
    link(w);
    let b = new W {{ e: w.e, f: null }}; println(b.e.n.t);
    text(b.e, "new"); println(w.e.t);
    let h = list(c); println(h.n.n.t);
    let k = node(h); println(k.n.t);
    grow(c); println(c.s);
    let z = new E {{ t: c.s, n: null }}; let y = node(z); println(y.n.t);
    queues();
}}
"#
    );
    runs_unowned("shared_valid", &source, "c0\nnew\nc0\nc0\nc01\nc01\n4\n5\n");
}
