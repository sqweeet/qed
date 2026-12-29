//! Structs that are stored by value and own memory. Each one lies in a
//! variable, a field or an element, and all other values are copies.

use super::{rejected, runs};

const HEAD: &str = r#"
struct Row { own city: str; n: int; }
struct Pair { a: Row; own b: Row; k: int; }
struct Heap { r: Row; }
struct Db { own rows: *Vec<Row>; last: Row; own list: Row[]; }
enum Cell { Full(Row), Empty }
fn mk(i: int) -> Row { return Row { city: f"city {i}", n: i }; }
fn pr(i: int) -> Pair { return Pair { a: mk(i), b: mk(i + 1), k: i }; }
fn vc(n: int) -> *Vec<Row> { let v: *Vec<Row> = new_vec(); for i in 0..n { v.push(mk(i)); } return v; }
fn show(r: Row) { println(r.city, r.n); }
fn eat(own r: Row) { println("ate", r.city); }
fn same(r: Row) -> Row { return r; }
fn larger(a: Row, b: Row) -> Row { if a.n > b.n { return a; } return b; }
impl Row {
    fn rename(self, to: str) { self.city = to; }
    fn bump(self) { self.n += 1; }
    fn label(self) -> str { return f"{self.city}:{self.n}"; }
    fn me(self) -> *Row { return self; }
}
"#;

fn good(name: &str, body: &str, expected: &str) {
    runs(name, &format!("{HEAD}{body}"), expected);
}

/// Each body must be rejected, with this part of the message.
fn bad(name: &str, part: &str, bodies: &[&str]) {
    for body in bodies {
        let main = if body.contains("fn main") { body.to_string() } else { format!("fn main() {{ {body} }}") };
        rejected(name, &format!("{HEAD}{main}"), "E0406", &[part]);
    }
}

#[test]
fn a_variable_owns_its_struct() {
    good(
        "inline_local",
        r#"fn main() {
            let r = mk(1); show(r); r.city = f"x{r.n}"; r.rename(r.city + "y"); r.bump(); println(r.label());
            for i in 3..5 { r = mk(i); }
            show(r); show(mk(8)); println(mk(9).label(), r == mk(4), r);
            let q = move r; let c = move q.city; println(c, q.city == null);
            let lit = Row { city: "lit", n: 0 }; lit.city = "other"; lit.city = f"n{q.n}"; eat(move lit);
            defer println("end", q.n);
        }"#,
        "city 1 1\nx1y:2\ncity 4 4\ncity 8 8\ncity 9:9 true Row { city: \"city 4\", n: 4 }\ncity 4 true\nate n4\nend 4\n",
    );
    good(
        "inline_paths",
        r#"fn find(i: int) -> Row { let a = mk(i); let b = mk(i + 1); if i == 1 { return a; } if i == 2 { return b; } a.city = "none"; return a; }
        fn main() {
            for i in 1..4 { show(find(i)); }
            for i in 0..3 { let r = mk(i); if r.n == 1 { eat(move r); } else { r.city = "kept"; show(r); } }
        }"#,
        "city 1 1\ncity 3 3\nnone 3\nkept 0\nate city 1\nkept 2\n",
    );
}

#[test]
fn a_copy_shares_what_the_original_owns() {
    good(
        "inline_copy",
        r#"fn main() {
            let r = mk(1); let b = r; b.n = 7; println(b.city, b.n, r.n);
            let c = same(r); println(c.city, larger(r, mk(2)).city);
            for i in 0..2 { b = r; println(b.city); r.city = f"n{i}"; }
        }"#,
        "city 1 7 1\ncity 1 city 2\ncity 1\nn0\n",
    );
    bad(
        "inline_copy_ends",
        "points to freed memory",
        &[
            r#"let r = mk(1); let b = r; r.city = f"n{1}"; println(b.city);"#,
            r#"let r = mk(1); let b = r; let q = move r; println(b.city);"#,
            r#"let r = mk(1); let c = larger(r, r); r.rename("x"); println(c.city);"#,
            r#"let r = mk(0); if r.n == 0 { let t = mk(1); r = t; } println(r.city);"#,
            r#"let p = pr(1); let a = p.a; p.a = mk(2); println(a.city);"#,
            r#"let h = new Heap { r: mk(1) }; let q = h; let r = q.r; h.r.rename("k"); println(r.city);"#,
            r#"let v = vc(2); let r = v[0]; v[0] = mk(5); println(r.city);"#,
            r#"let v = [mk(1), mk(2)]; let c = v[0]; v[1].rename("r"); println(c.city);"#,
            r#"let e = Cell.Full(mk(1)); let r = mk(0); if let Cell.Full(x) = e { r = x; } e = Cell.Empty; println(r.city);"#,
        ],
    );
    bad(
        "inline_copy_returned",
        "cannot return a value borrowed from local 'r'",
        &["fn f() -> Row { let r = mk(3); let b = r; return b; } fn main() { show(f()); }"],
    );
}

/// The copy and the original would both free the string.
#[test]
fn a_copy_must_not_change_what_the_original_owns() {
    bad(
        "inline_copy_changed",
        "is only a copy of a struct with another owner",
        &[
            r#"let r = mk(1); let b = r; b.city = "x";"#,
            r#"let r = mk(1); let b = r; b.rename("x");"#,
            r#"let r = mk(1); let b = r; let c = move b.city;"#,
            r#"fn f(r: Row) { r.city = "x"; } fn main() { f(mk(1)); }"#,
            r#"for r in vc(3) { r.city = "x"; }"#,
            r#"let e = Cell.Full(mk(1)); if let Cell.Full(r) = e { r.rename("x"); }"#,
            // Through a pointer to the copy.
            r#"let r = mk(1); let b = r; let p = b.me(); p.city = "x";"#,
            r#"let r = mk(1); let b = r; let p = b.me(); let c = move p.city;"#,
            r#"let p = pr(1); let b = p; let q = b.a.me(); q.city = "x";"#,
            r#"fn set(p: *Row) { p.city = "x"; } fn f(r: Row) { set(r.me()); } fn main() { f(mk(1)); }"#,
            r#"struct Keep { p: *Row; } impl Row { fn reg(self, k: *Keep) { k.p = self; } }
            fn main() { let k = new Keep { p: null }; let r = mk(1); let b = r; b.reg(k); k.p.city = "x"; }"#,
        ],
    );
    bad(
        "inline_copy_given",
        "so it cannot be given to",
        &[
            "let v = vc(1); let r = v[0]; v.push(r);",
            "let v = [mk(1), mk(2)]; v[1] = v[0];",
            "let p = pr(1); p.a = p.b;",
            "let r = mk(1); let b = r; eat(b);",
        ],
    );
    bad(
        "inline_mixed",
        "gets a new struct on some paths",
        &["let a = mk(1); let b = a; if a.n == 1 { b = mk(2); } println(b.city);"],
    );
}

#[test]
fn fields_and_elements_own_their_structs() {
    good(
        "inline_nested",
        r#"fn main() {
            let p = pr(1); p.a.city = "new"; p.b = mk(9); println(p.a.city, p.b.city);
            let t = move p.a; p.a = move p.b; p.b = t; println(p.a.city, p.b.city);
            let h = new Heap { r: mk(1) }; h.r.rename("heap"); println(h.r.city); h.r = mk(4);
            let r = move h.r; println(r.city, h.r.city == null);
        }"#,
        "new city 9\ncity 9 new\nheap\ncity 4 true\n",
    );
    good(
        "inline_containers",
        r#"fn main() {
            let v = vc(20); v[3].city = "set"; v[4].rename("four"); v[5] = mk(50); v.swap(0, 5);
            println(v[3].city, v[4].city, v[0].city); println(v.pop().city); println(v.remove(1).city, v.len);
            v.sort_by(down); println(v[0].city); let c = move v[0].city; println(c, v[0].city == null); v.clear();
            let a = make Row[3]; println(a[1].city == null); a[1] = mk(1); let t = move a[1]; println(t.city, a[1].n);
            let d = Db { rows: vc(3), last: mk(5), list: [mk(6), mk(7)] };
            d.rows[1].city = "in"; d.list[1].rename("li"); d.last = mk(8); println(d.rows[1].city, d.list[1].city, d.last.city);
            d.list = [mk(1)]; println(d.list[0].city);
        }
        fn down(a: Row, b: Row) -> int { return b.n - a.n; }"#,
        "set four city 50\ncity 19\ncity 1 18\ncity 50\ncity 50 true\ntrue\ncity 1 0\nin li city 8\ncity 1\n",
    );
    good(
        "inline_tree",
        r#"struct Dir { own name: str; own kids: Dir[]; }
        fn dir(n: int) -> Dir { let kids = make Dir[n]; for i in 0..n { kids[i] = dir(n - 1); } return Dir { name: f"d{n}", kids: kids }; }
        fn count(d: Dir) -> int { let n = 1; for k in d.kids { n += count(k); } return n; }
        fn main() { let d = dir(4); println(count(d), d.kids[2].name); d.kids[1] = dir(1); println(count(d)); }"#,
        "65 d3\n51\n",
    );
}

#[test]
fn options_and_results_carry_owning_structs() {
    good(
        "inline_enums",
        r#"fn half(i: int) -> Option<Row> { if i % 2 == 0 { return Some(mk(i)); } return None; }
        fn load(i: int) -> Result<Row, str> { if i > 0 { return Ok(mk(i)); } return Err(f"bad {i}"); }
        fn next(i: int) -> Result<Row, str> { let r = load(i)?; r.city = r.city + "!"; return Ok(r); }
        fn main() {
            for i in 1..3 { if let Option.Some(r) = half(i) { r.city = r.city + "?"; println(r.city); } }
            println(half(1).unwrap_or(mk(9)).city, half(4).unwrap_or(mk(9)).city);
            for i in 0..2 { match next(i) { Result.Ok(r) => { println(r.city); } Result.Err(e) => { println(e); } } }
        }"#,
        "city 2?\ncity 9 city 4\nbad 0\ncity 1!\n",
    );
}

#[test]
fn a_call_that_changes_an_argument_must_not_use_its_copy() {
    good(
        "inline_calls",
        r#"fn f(h: *Heap, r: Row) { println(r.city); h.r = mk(5); }
        fn set(r: *Row) -> int { r.city = "set"; return 1; }
        fn two(r: Row, k: int) { println(r.city, k); }
        fn main() {
            let h = new Heap { r: mk(1) }; f(h, h.r); println(h.r.city);
            let p = new Row { city: f"p{1}", n: 1 }; let r = mk(3); two(r, set(p)); println(p.city);
            let v = vc(1); let t = mk(4); v.push(t); println(v[1].city);
        }"#,
        "city 1\ncity 5\ncity 3 1\nset\ncity 4\n",
    );
    bad(
        "inline_clash",
        "and use it after that",
        &[
            "fn f(h: *Heap, r: Row) { h.r = mk(5); println(r.city); } fn main() { let h = new Heap { r: mk(1) }; f(h, h.r); }",
            r#"impl Row { fn both(self, o: Row) { self.city = "x"; println(o.city); } } fn main() { let r = mk(1); r.both(r); }"#,
        ],
    );
}

#[test]
fn a_raw_buffer_has_no_owner_for_the_elements() {
    rejected(
        "inline_raw",
        &format!("{HEAD}fn main() {{ let r = new Row[5]; }}"),
        "E0301",
        &["nobody would free what the elements of this buffer own", "make Row[n]"],
    );
}
