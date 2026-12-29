//! `Result<*T, E>`: what one payload borrows is no borrow of the other.

use super::{rejected, runs};

const STORE: &str = r#"
enum Fault { Io(str), Busy(str) }
struct Page { n: int; own text: str; }
struct Store { own pages: *Vec<*Page>; limit: int; }
struct Walk { store: *Store; at: int; }
impl Store {
    fn fetch(self, i: int) -> Result<*Page, Fault> {
        if i >= self.limit { return Err(Fault.Busy(f"page {i} of {self.limit}")); }
        return Ok(self.pages[i]);
    }
    fn walk(self, at: int) -> Result<*Walk, Fault> {
        self.fetch(at)?;
        return Ok(new Walk { store: self, at: at });
    }
}
fn open(limit: int) -> *Store {
    let s = new Store { pages: new_vec<*Page>(), limit: limit };
    for i in 0..3 { s.pages.push(new Page { n: i * 10, text: f"text of page {i}" }); }
    return s;
}
"#;

fn good(name: &str, body: &str, expected: &str) {
    runs(name, &format!("{STORE}{body}"), expected);
}

fn bad(name: &str, body: &str, parts: &[&str]) {
    rejected(name, &format!("{STORE}{body}"), "E0406", parts);
}

#[test]
fn an_error_outlives_the_object_that_failed() {
    good(
        "error_of_a_view",
        "fn sum(s: *Store, n: int) -> Result<int, Fault> {
             let total = 0;
             for i in 0..n { total += s.fetch(i)?.n; }
             return Ok(total);
         }
         fn run(limit: int, n: int) -> Result<int, Fault> {
             let s = open(limit);
             s.fetch(0)?;
             return Ok(sum(s, n)?);
         }
         fn main() { println(run(3, 3), run(2, 3), run(0, 1)); }",
        "Ok(30) Err(Busy(\"page 2 of 2\")) Err(Busy(\"page 0 of 0\"))\n",
    );
    // The good payload is a new object that holds a borrow.
    good(
        "error_of_a_holder",
        "fn step(s: *Store, at: int) -> Result<int, Fault> {
             let w = s.walk(at)?;
             return Ok(w.store.pages[w.at].n);
         }
         fn run(at: int) -> Result<int, Fault> {
             let s = open(2);
             let n = step(s, at)?;
             let w = s.walk(at)?;
             return Ok(n + w.at);
         }
         fn main() { println(run(1), run(5)); }",
        "Ok(11) Err(Busy(\"page 5 of 2\"))\n",
    );
    good(
        "error_by_hand",
        "fn run(at: int) -> Fault {
             let s = open(1);
             let r = s.fetch(at);
             match move r {
                 Ok(page) => { return Fault.Io(page.text); }
                 Err(e) => { return e; }
             }
         }
         fn main() { println(run(0)); println(run(7)); }",
        "Io(\"text of page 0\")\nBusy(\"page 7 of 1\")\n",
    );
}

#[test]
fn the_payload_with_the_borrow_is_still_checked() {
    bad(
        "view_escapes",
        "fn run() -> Result<*Page, Fault> { let s = open(3); let p = s.fetch(1)?; return Ok(p); }
         fn main() { println(run()); }",
        &["'s'", "freed when the function returns"],
    );
    bad(
        "view_after_free",
        "fn main() { let s = open(3); let r = s.fetch(1); free(s); match r { Ok(p) => println(p.n), Err(e) => println(e) } }",
        &["'s'"],
    );
    bad(
        "holder_escapes",
        "fn run() -> Result<*Walk, Fault> { let s = open(3); let w = s.walk(1)?; return Ok(w); }
         fn main() { println(run()); }",
        &["'s'"],
    );
    // Both payloads borrow.
    bad(
        "error_borrows_too",
        "fn pick(s: *Store, ok: bool) -> Result<*Page, *Vec<*Page>> {
             if ok { return Ok(s.pages[0]); }
             return Err(s.pages);
         }
         fn run(ok: bool) -> Result<int, *Vec<*Page>> { let s = open(3); let p = pick(s, ok)?; return Ok(p.n); }
         fn main() { println(run(false).is_ok()); }",
        &["'s'"],
    );
    // The same payload type on both sides.
    bad(
        "equal_payloads",
        "fn pick(s: *Store, ok: bool) -> Result<*Page, *Page> {
             if ok { return Ok(s.pages[0]); }
             return Err(new Page { n: 1, text: \"\" });
         }
         fn main() { }
         fn run(ok: bool) -> Result<int, *Page> { let s = open(3); let p = pick(s, ok)?; return Ok(p.n); }",
        &[],
    );
}

/// A borrow that is stored through a payload after the paths have met.
#[test]
fn later_stores_reach_every_payload() {
    bad(
        "store_through_error",
        "struct Note { page: *Page; }
         struct Good { page: *Page; }
         fn make_one(s: *Store, ok: bool) -> Result<*Good, *Note> {
             if ok { return Ok(new Good { page: s.pages[0] }); }
             return Err(new Note { page: null });
         }
         fn run(ok: bool) -> Result<int, *Note> {
             let s = open(3);
             let r = make_one(s, ok);
             match r { Ok(g) => println(g.page.n), Err(note) => { note.page = s.pages[1]; } }
             match move r { Ok(g) => { return Ok(1); } Err(note) => { return Err(note); } }
         }
         fn main() { match run(false) { Ok(n) => println(n), Err(note) => println(note.page.n) } }",
        &["'s'"],
    );
    // The error takes the good payload over.
    bad(
        "payload_changes_sides",
        "struct Lost { own walk: *Walk; }
         fn turn(own r: Result<*Walk, *Lost>) -> Result<*Walk, *Lost> {
             match move r { Ok(w) => { return Err(new Lost { walk: w }); } Err(l) => { return Err(l); } }
         }
         fn start(s: *Store) -> Result<*Walk, *Lost> { return Ok(new Walk { store: s, at: 0 }); }
         fn run() -> Result<int, *Lost> {
             let s = open(3);
             let w = turn(start(s))?;
             return Ok(w.at);
         }
         fn main() { match run() { Ok(n) => println(n), Err(l) => println(l.walk.store.limit) } }",
        &["'s'"],
    );
    // A nested enum: only the outer payload counts.
    bad(
        "nested",
        "fn find(s: *Store, i: int) -> Result<Option<*Page>, Fault> {
             if i < 0 || i > 9 { return Err(Fault.Io(\"far\")); }
             if i > 2 { return Ok(None); }
             return Ok(Some(s.pages[i]));
         }
         fn run(i: int) -> Result<Option<*Page>, Fault> { let s = open(3); let p = find(s, i)?; return Ok(p); }
         fn main() { println(run(1)); }",
        &["'s'"],
    );
}

const VIEWS: &str = "
    struct P { n: int; }
    struct View { p: *P; root: int; }
    fn view(p: *P, n: int) -> Result<View, str> {
        if n > 100 { return Err(\"big\"); }
        return Ok(View { p: p, root: n });
    }
    fn nested(p: *P) -> Result<Option<View>, str> { return Ok(Some(View { p: p, root: 1 })); }
";

/// An enum with an owned payload used to count as the owner of what a small
/// struct in another payload points to.
#[test]
fn a_struct_payload_with_a_plain_pointer_can_leave_its_enum() {
    let main = "
        fn both(p: *P, n: int) -> View { return view(p, n).get_or(View { p: p, root: 2 }); }
        fn sum(p: *P) -> Result<int, str> { let v = view(p, 5)?; return Ok(v.root + v.p.n); }
        fn main() {
            let p = new P { n: 7 };
            println(both(p, 1).root, both(p, 101).root, both(p, 1).p.n);
            match sum(p) { Ok(n) => println(n), Err(e) => println(e) }
            match nested(p).get_or(None) { Some(v) => println(v.p.n), None => println(0) }
        }";
    runs("struct_payload", &format!("{VIEWS}{main}"), "1 2 7\n12\n7\n");
}

#[test]
fn a_struct_payload_still_borrows_what_it_points_to() {
    let bad = |name: &str, body: &str| rejected(name, &format!("{VIEWS}{body}"), "E0406", &["'p'"]);
    bad(
        "struct_payload_local",
        "fn f() -> View { let p = new P { n: 1 }; return view(p, 1).get_or(View { p: p, root: 2 }); }
         fn main() { println(f().p.n); }",
    );
    bad(
        "struct_payload_freed",
        "fn main() {
             let p = new P { n: 1 };
             let d = new P { n: 3 };
             let v = view(p, 1).get_or(View { p: d, root: 2 });
             free(p);
             println(v.p.n);
         }",
    );
    bad(
        "struct_payload_nested",
        "fn main() {
             let p = new P { n: 1 };
             let o = nested(p).get_or(None);
             free(p);
             match o { Some(v) => println(v.p.n), None => println(0) }
         }",
    );
}
