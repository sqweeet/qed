//! Loops that give a plain field of every element of a container a new value.

use super::{rejected, runs};

const HEAD: &str = r#"
import std/vec { Vec, new_vec };
struct Act { own name: str; target: *Act; hp: int; note: str; }
struct World { own acts: *Vec<*Act>; own dead: *Vec<*Act>; }
fn act(i: int) -> *Act { return new Act { name: f"a{i}", target: null, hp: i, note: "" }; }
fn world() -> *World {
    let w = new World { acts: new_vec<*Act>(), dead: new_vec<*Act>() };
    for i in 0..3 { w.acts.push(act(i)); }
    return w;
}
fn aim(w: *World) { for a in w.acts { a.target = w.acts.get(w.acts.len - 1); a.note = a.target.name; } }
fn show(w: *World) { for a in w.acts { println(a.name, a.note, a.target == null); } }
fn targets(w: *World) { for a in w.acts { if a.target != null { println(a.target.name); } } }
"#;

fn bad(name: &str, body: &str) {
    rejected(name, &format!("{HEAD}{body}"), "E0406", &["points to freed memory"]);
}

fn good(name: &str, body: &str, expected: &str) {
    runs(name, &format!("{HEAD}{body}"), expected);
}

const CLEARED: &str = "a0  true\na1  true\n";

#[test]
fn a_loop_clears_the_field_of_every_element() {
    good(
        "clear_each",
        r#"fn main() {
            let w = world(); aim(w);
            for a in w.acts { a.target = null; a.note = ""; }
            w.acts.pop(); show(w);
        }"#,
        CLEARED,
    );
    good(
        "clear_each_method",
        r#"impl Act { fn calm(self) { self.target = null; self.note = ""; } }
        fn main() { let w = world(); aim(w); for a in w.acts { a.calm(); } w.acts.pop(); show(w); }"#,
        CLEARED,
    );
    good(
        "clear_each_vec",
        r#"fn main() {
            let w = world(); let v = new_vec<*Act>(); v.push(act(8));
            for a in v { a.target = w.acts.get(0); println(a.target.name); }
            for a in v { a.target = null; }
            w.acts.clear();
            for a in v { println(a.target == null, a.name); }
        }"#,
        "a0\ntrue a8\n",
    );
}

#[test]
fn a_function_clears_the_field_of_every_element() {
    good(
        "clear_each_call",
        r#"fn calm(w: *World) { for a in w.acts { a.target = null; a.note = ""; } }
        fn main() { let w = world(); aim(w); calm(w); w.acts.pop(); show(w); }"#,
        CLEARED,
    );
    good(
        "clear_each_call_vec",
        r#"fn wipe(v: *Vec<*Act>) { for a in v { a.target = null; a.note = ""; } }
        fn main() { let w = world(); aim(w); wipe(w.acts); w.acts.pop(); show(w); }"#,
        CLEARED,
    );
    // The element that comes out was cleared with the others.
    good(
        "clear_each_then_take",
        r#"fn first(w: *World) -> *Act { for a in w.acts { a.target = null; } return w.acts.pop(); }
        fn main() { let w = world(); aim(w); let c = first(w); w.acts.clear(); println(c.name, c.target == null); }"#,
        "a2 true\n",
    );
    good(
        "clear_each_then_move",
        r#"fn bury(w: *World) {
            for a in w.acts { a.target = null; a.note = ""; }
            while w.acts.len > 2 { w.dead.push(w.acts.pop()); }
        }
        fn main() { let w = world(); aim(w); bury(w); show(w); aim(w); println(w.acts.get(0).target.name); }"#,
        "a0  true\na1  true\na1\n",
    );
}

#[test]
fn an_element_that_was_skipped_keeps_its_borrow() {
    let programs = [
        ("each_if", "for a in w.acts { if a.hp > 0 { a.target = null; } }"),
        ("each_break", "for a in w.acts { a.target = null; if a.hp == 1 { break; } }"),
        ("each_continue", "for a in w.acts { if a.hp == 1 { continue; } a.target = null; }"),
        // The other container has other elements.
        ("each_other", "for a in w.dead { a.target = null; }"),
        // Its elements had their turn before.
        ("each_late", "let l = w.acts.get(0); for a in w.acts { a.target = null; l.target = w.acts.get(2); l = a; }"),
    ];
    for (name, clear) in programs {
        bad(name, &format!("fn main() {{ let w = world(); aim(w); {clear} w.acts.pop(); targets(w); }}"));
    }
    bad(
        "each_return",
        r#"fn calm(w: *World) { for a in w.acts { if a.hp == 0 { return; } a.target = null; } }
        fn main() { let w = world(); aim(w); calm(w); w.acts.pop(); targets(w); }"#,
    );
    // Variables with the names that a `for` loop uses inside do not make a loop.
    bad(
        "each_fake",
        r#"fn main() {
            let v = new_vec<*Act>(); for i in 0..3 { v.push(act(i)); }
            for a in v { a.target = v.get(2); }
            let __for_iter = v; let __for_data = v.data; let i = 0;
            { while i < 1 { let x = __for_data[i]; x.target = null; i += 1; } }
            v.pop(); println(v.get(1).target.name);
        }"#,
    );
}

#[test]
fn an_element_that_was_away_keeps_its_borrow() {
    let last = "w.acts.set(0, act(5)); targets(w); }";
    let near = "for a in w.acts { a.target = w.acts.get(0); }";
    bad(
        "each_away",
        &format!(
            "fn main() {{ let w = world(); {near} let c = w.acts.pop();
            for a in w.acts {{ a.target = null; }} w.acts.push(c); {last}"
        ),
    );
    bad(
        "each_away_call",
        &format!(
            "fn odd(w: *World) {{ let c = w.acts.pop(); for a in w.acts {{ a.target = null; }} w.acts.push(c); }}
            fn main() {{ let w = world(); {near} odd(w); {last}"
        ),
    );
    bad(
        "each_away_result",
        r#"fn first(w: *World) -> *Act { let c = w.acts.pop(); for a in w.acts { a.target = null; } return c; }
        fn main() { let w = world(); aim(w); let c = first(w); w.acts.clear(); println(c.name, c.target.name); }"#,
    );
}

#[test]
fn what_the_loop_stores_itself_stays() {
    bad(
        "each_new_borrow",
        r#"fn main() {
            let w = world(); aim(w); let s = act(9);
            for a in w.acts { a.note = s.name; }
            s.name = "x"; show(w);
        }"#,
    );
    // The next pass frees what this one stored.
    bad(
        "each_freed_by_next",
        r#"fn main() {
            let w = world(); aim(w); let s = act(9);
            for a in w.acts { s.name = f"n{a.hp}"; a.note = s.name; }
            for a in w.acts { println(a.note); }
        }"#,
    );
}

#[test]
fn a_plain_pointer_to_the_elements_of_a_vec_borrows_them() {
    for body in ["let a = d[0]; v.clear(); println(a);", "v.clear(); println(d[0]);", "v.pop(); println(d[0]);"] {
        let source = format!(
            r#"import std/vec {{ Vec, new_vec }};
            fn use_after(v: *Vec<str>, d: *str) {{ {body} }}
            fn main() {{ let v = new_vec<str>(); v.push(f"text {{1}}"); use_after(v, v.data); }}"#
        );
        rejected("elements_pointer", &source, "E0406", &["may release 'v.data' and use it after that"]);
    }
}
