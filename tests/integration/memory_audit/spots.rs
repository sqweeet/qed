//! Plain fields of objects inside other objects: each field is separate, and a
//! new value replaces the old one.

use super::{rejected, runs};

const HEAD: &str = r#"
import std/vec { Vec, new_vec };
struct Item { own name: str; }
struct Ui { cur: *Item; title: str; note: str; own label: str; }
struct App { own ui: *Ui; own items: *Vec<*Item>; own name: str; }
fn item(n: int) -> *Item { return new Item { name: f"i{n}" }; }
fn ui() -> *Ui { return new Ui { cur: null, title: "", note: "", label: "l" }; }
fn app() -> *App {
    let a = new App { ui: ui(), items: new_vec<*Item>(), name: f"app{1}" };
    a.items.push(item(1)); a.items.push(item(2)); return a;
}
impl App {
    fn pick(self, i: int) { if i >= 0 && i < self.items.len { self.ui.cur = self.items.get(i); self.ui.title = self.ui.cur.name; } }
    fn drop_last(self) { self.ui.cur = null; self.ui.title = ""; if self.items.len > 0 { self.items.pop(); } }
}
fn title(a: *App) { println(a.ui.title); }
fn current(a: *App) { println(a.ui.cur.name); }
"#;

fn bad(name: &str, body: &str, parts: &[&str]) {
    rejected(name, &format!("{HEAD}{body}"), "E0406", parts);
}

fn good(name: &str, body: &str, expected: &str) {
    runs(name, &format!("{HEAD}{body}"), expected);
}

const DEAD: &str = "points to freed memory";

#[test]
fn a_new_value_replaces_the_old_one() {
    good(
        "reset_before_release",
        r#"fn main() {
            let a = app(); if a.items.len > 0 { a.ui.cur = a.items.get(0); println(a.ui.cur.name); }
            a.ui.cur = null; a.items.clear(); println(a.ui.cur == null);
            a.ui.title = a.name; a.ui.note = "n"; a.name = "z"; println(a.ui.note); a.ui.title = a.name; println(a.ui.title);
        }"#,
        "i1\ntrue\nn\nz\n",
    );
    good(
        "reset_by_a_method",
        "fn main() { let a = app(); a.pick(1); title(a); a.drop_last(); title(a); a.pick(0); title(a); current(a); }",
        "i2\n\ni1\ni1\n",
    );
    good(
        "reset_before_the_lender_dies",
        r#"fn main() { let a = app(); { let x = item(7); a.ui.note = x.name; println(a.ui.note); a.ui.note = "-"; } println(a.ui.note, a.ui.title); }"#,
        "i7\n- \n",
    );
    good(
        "reset_in_elements",
        r#"fn main() {
            let v = new_vec<*App>(); v.push(app()); v.push(app());
            for a in v { a.pick(1); title(a); a.drop_last(); let x = item(8); a.ui.note = x.name; print(a.ui.note, ""); a.ui.note = "own"; }
            for a in v { println(a.ui.title, a.ui.note); a.ui.title = a.name; a.name = "k"; a.ui.title = "t"; println(a.ui.title); }
        }"#,
        "i2\ni8 i2\ni8  own\nt\n own\nt\n",
    );
    good(
        "reset_after_a_swap",
        r#"fn renew(a: *App) { a.ui.cur = null; a.ui.title = "r"; }
         fn main() {
            let a = app(); let b = app(); a.pick(0); b.pick(1);
            let old = move a.ui; a.ui = move b.ui; renew(a); b.items.clear(); println(a.ui.title, old.title);
        }"#,
        "r i1\n",
    );
}

#[test]
fn other_fields_keep_their_borrows() {
    bad("another_field", r#"fn main() { let a = app(); a.ui.title = a.name; a.ui.note = ""; a.name = "z"; println(a.ui.title); }"#, &[DEAD, "'a'"]);
    bad("one_of_two_fields", "fn main() { let a = app(); a.pick(0); a.ui.cur = null; a.items.clear(); println(a.ui.title); }", &[DEAD, "'a'"]);
    bad("read_by_a_function", "fn main() { let a = app(); a.pick(0); a.items.clear(); current(a); }", &[DEAD, "'a'"]);
    bad(
        "reset_on_one_path",
        r#"fn part(a: *App) { if a.items.len > 1 { a.ui.title = ""; } }
         fn main() { let a = app(); a.pick(0); part(a); a.items.clear(); println(a.ui.title); }"#,
        &[DEAD, "'a'"],
    );
}

#[test]
fn other_objects_keep_their_borrows() {
    bad(
        "another_element",
        r#"fn main() {
            let v = new_vec<*App>(); v.push(app()); v.push(app()); for a in v { a.pick(0); }
            if v.len > 1 { let a = v.get(0); let b = v.get(1); a.ui.title = ""; a.ui.cur = null; b.items.clear(); println(b.ui.title); }
        }"#,
        &[DEAD],
    );
    bad(
        "the_part_moved_to_another_element",
        r#"fn main() {
            let v = new_vec<*App>(); v.push(app()); v.push(app());
            if v.len > 1 {
                let a = v.get(0); let b = v.get(1); a.pick(0); let u = move a.ui; b.ui = u;
                a.ui = ui(); a.ui.title = ""; a.items.clear(); println(b.ui.title);
            }
        }"#,
        &[DEAD],
    );
    bad(
        "the_part_moved_out",
        r#"fn main() {
            let a = app(); let x = item(7); a.ui.note = x.name; let old = move a.ui;
            a.ui = ui(); a.ui.note = ""; x.name = "q"; println(old.note);
        }"#,
        &[DEAD, "'x'"],
    );
    bad(
        "parts_swapped_by_a_function",
        r#"fn swap(a: *App, b: *App) { a.ui.cur = null; let t = move a.ui; a.ui = move b.ui; b.ui = t; }
         fn main() { let a = app(); let b = app(); a.pick(0); b.pick(1); swap(a, b); b.items.clear(); println(a.ui.title); }"#,
        &[DEAD, "'b'"],
    );
}
