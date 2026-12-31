//! Plain pointers that are freed or get an owner. The compiler does not check
//! that no other copy is used later, so the report has to count every place.

use super::temp_test_dir;
use qed::prover::{VerificationReport, VerifyMode};
use std::fs;

const HEAD: &str = r#"
import std/map { Map, new_map };
struct E { n: int; own t: str; }
struct W { e: *E; f: *E; }
struct O { own e: *E; }
struct H { own k: K; }
struct Q<T> { v: T; }
enum K { None, One(*E) }
interface G { fn gulp(self, own e: *E); }
struct S { n: int; }
impl G for S { fn gulp(self, own e: *E) { self.n = e.n; } }
impl E { fn close(own self) {} }
let g: *W = new W { e: null, f: null };
fn made(n: int) -> *E { return new E { n: n, t: f"t{n}" }; }
fn eat(own e: *E) {}
fn free_it(e: *E) { free(e); }
fn get(w: *W) -> *E { return w.e; }
fn one(w: *W) -> K { return K.One(w.e); }
fn put<T>(own x: T) {}
"#;

/// Name, more functions, the body, and the places: what they name and the
/// line of the body, or 0 for one of the functions.
type Case = (&'static str, &'static str, &'static str, &'static [(&'static str, usize)]);

const GIVEN: &[Case] = &[
    ("free", "", "free(w.e);", &[("'w.e' is freed", 1)]),
    ("free_again", "", "free(w.e);\nw.e = made(2);\nfree(w.e);", &[("'w.e' is freed", 1), ("'w.e' is freed", 3)]),
    ("defer", "", "defer free(w.e);\nprintln(w.e.n);", &[("'w.e' is freed", 1)]),
    ("cast", "", "free(w.e as ptr);", &[("'w.e' is freed", 1)]),
    ("local", "", "let x = w.e;\nfree(x);", &[("'x' is freed", 2)]),
    ("returned", "", "free(get(w));", &[("pointer is freed", 1)]),
    ("element", "", "let v = [w];\nfree(v[0].e);", &[("'v[..].e' is freed", 2)]),
    ("loop", "", "for i in 0..2 {\nfree(w.e);\nw.e = made(i);\n}", &[("'w.e' is freed", 2)]),
    ("branch", "", "let x = w.f;\nif x == null { x = w.e; }\nfree(x);", &[("'x' is freed", 3)]),
    ("closure", "", "let f = fn() {\nfree(w.e);\n};\nf();", &[("'w.e' is freed", 2)]),
    ("module", "", "g.e = made(1);\nfree(g.e);", &[("'g.e' is freed", 2)]),
    ("own_param", "", "eat(w.e);", &[("'w.e' gets an owner", 1)]),
    ("freeing_param", "", "free_it(w.e);", &[("'w.e' gets an owner", 1)]),
    ("method", "", "w.e.close();", &[("'w.e' gets an owner", 1)]),
    ("interface", "fn dyn(s: G, w: *W) { s.gulp(w.e); }", "dyn(new S { n: 0 }, w);", &[("'w.e' gets an owner", 0)]),
    ("own_field", "", "let o = new O { e: null };\no.e = w.e;", &[("'w.e' gets an owner", 2)]),
    ("literal", "", "let o = O { e: w.e };", &[("'w.e' gets an owner", 1)]),
    ("result", "fn wrap(w: *W) -> *O { return new O { e: w.e }; }", "let o = wrap(w);", &[("'w.e' gets an owner", 0)]),
    ("tuple", "", "let t = (w.e, 1);", &[("'w.e' gets an owner", 1)]),
    ("vec", "", "let v = new_vec<*E>();\nv.push(w.e);", &[("'w.e' gets an owner", 2)]),
    ("map", "", "let m = new_map<str, *E>();\nm.insert(\"a\", w.e);", &[("'w.e' gets an owner", 2)]),
    ("enum", "", "let h = new H { k: one(w) };", &[("pointer gets an owner", 1)]),
    ("payload", "", "match one(w) {\nK.One(x) => { free(x); }\n_ => {}\n}", &[("'x' is freed", 2)]),
    // Two types, one place.
    ("generic", "fn end<T>(q: *Q<T>) { put<T>(q.v); }", "end(new Q<*E> { v: made(1) });\nend(new Q<*W> { v: null });", &[("'q.v' gets an owner", 0)]),
];

/// The compiler knows the owner, or nothing is freed.
const KNOWN: &[(&str, &str)] = &[
    ("object", "let x = made(1);\nfree(x);"),
    ("slice", "let a = [1, 2];\nfree(a);"),
    ("sometimes", "let x: *E = null;\nif w.f == null { x = made(1); }\nfree(x);"),
    ("field", "let o = new O { e: made(1) };\nfree(o.e);\no.e = made(2);\neat(move o.e);"),
    ("borrowing_enum", "{ let k = one(w); }\nmatch one(w) { K.One(x) => { println(x.n); } _ => {} }"),
    ("plain_copy", "w.f = w.e;\nw.e = null;\nprintln(w.f.n);"),
    ("library", "let v = [3, 1];\nv.sort();\nprintln(f\"{v}\".trim());\nlet m = new_map<str, *E>();\nm.insert(\"a\", made(1));"),
];

fn report(name: &str, functions: &str, body: &str) -> (VerificationReport, usize) {
    let head = format!("{HEAD}{functions}\nfn main() {{\nlet w = new W {{ e: made(5), f: null }};\n");
    let dir = temp_test_dir(name);
    let file = dir.join("main.qed");
    fs::write(&file, format!("{head}{body}\n}}\n")).unwrap();
    let report = qed::verify_file(&file, VerifyMode::Strict, false).unwrap_or_else(|e| panic!("{name}: {e}"));
    (report, head.lines().count())
}

#[test]
fn every_free_of_a_plain_pointer_is_counted() {
    for (name, functions, body, places) in GIVEN {
        let (report, before) = report(&format!("unchecked_{name}"), functions, body);
        let text = report.format_text("main.qed");
        let lines: Vec<&str> = text.lines().filter(|line| line.starts_with("  [UNCHECKED] ")).collect();
        assert_eq!(lines.len(), places.len(), "{name}: {text}");
        assert_eq!(report.unchecked_frees.len(), places.len(), "{name}");
        for (line, (what, at)) in lines.iter().zip(*places) {
            let at = if *at == 0 { before - 2 } else { before + at };
            assert!(line.contains(what) && line.ends_with(&format!("[main.qed:{at}]")), "{name}: line {at}, {what}\n{line}");
        }
        let count = match places.len() {
            1 => "1 unchecked free of a plain pointer".to_string(),
            n => format!("{n} unchecked frees of plain pointers"),
        };
        assert!(report.unchecked_note().ends_with(&count), "{name}: {text}");
        assert_eq!(report.to_json().matches("\"pointer\":").count(), places.len(), "{name}");
    }
}

#[test]
fn a_free_with_a_known_owner_is_not_counted() {
    for (name, body) in KNOWN {
        let (report, _) = report(&format!("unchecked_not_{name}"), "", body);
        assert!(report.unchecked_frees.is_empty(), "{name}: {}", report.format_text("main.qed"));
        assert!(report.to_json().contains("\"unchecked_frees\":[]"), "{name}");
    }
}
