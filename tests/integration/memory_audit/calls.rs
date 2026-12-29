//! What a call does to its arguments and what its result borrows from.

use super::{rejected, runs};

const HEAD: &str = r#"
import std/vec { Vec, new_vec };
struct G { n: int; }
fn g(n: int) -> *G { return new G { n: n }; }
"#;

fn bad(name: &str, body: &str, parts: &[&str]) {
    rejected(name, &format!("{HEAD}{body}"), "E0406", parts);
}

fn good(name: &str, body: &str, expected: &str) {
    runs(name, &format!("{HEAD}{body}"), expected);
}

#[test]
fn results_borrow_from_arguments() {
    bad(
        "one_of_two_arguments",
        "fn larger(a: *G, b: *G) -> *G { if a.n > b.n { return a; } return b; }
         fn main() { let x = g(1); let y = g(2); let m = larger(x, y); free(y); println(m.n); }",
        &["'m' points to freed memory", "'y' was freed"],
    );
    bad(
        "wrapper_of_get",
        r#"fn first(v: *Vec<str>) -> str { if v.len > 0 { return v.get(0); } return ""; }
         fn main() { let v = new_vec<str>(); v.push("item"); let f = first(v); v.clear(); println(f); }"#,
        &["'f' points to freed memory", "'v'"],
    );
    bad(
        "second_argument",
        r#"struct U { own name: str; }
         fn field(kind: int, u: *U) -> str { return u.name; }
         fn main() { let u = new U { name: "bob" }; let n = field(1, u); free(u); println(n); }"#,
        &["'n' points to freed memory", "'u' was freed"],
    );
    good(
        "larger_in_scope",
        "fn larger(a: *G, b: *G) -> *G { if a.n > b.n { return a; } return b; }
         fn main() { let x = g(1); let y = g(2); let m = larger(x, y); m.n += 5; println(m.n, y.n); }",
        "7 7\n",
    );
    good(
        "string_replaced_by_itself",
        r#"fn longer(a: str, b: str) -> str { if a.len > b.len { return a; } return b; }
         fn main() { let best = f"a{0}"; for i in 0..4 { let cur = f"b{i * 50}"; best = longer(best, cur); } let k = best; best = k; println(best); }"#,
        "b150\n",
    );
    good(
        "own_or_new",
        "fn next(own a: *G) -> *G { if a.n > 5 { return new G { n: 0 }; } a.n += 1; return a; }
         fn main() { let a = g(4); for i in 0..4 { a = next(move a); print(a.n, \"\"); } println(); }",
        "5 6 0 1 \n",
    );
}

#[test]
fn every_argument_may_be_changed() {
    bad(
        "container_passed_second",
        "fn wipe(kind: int, v: *Vec<*G>) { v.clear(); }
         fn main() { let v = new_vec<*G>(); v.push(g(41)); if v.len > 0 { let x = v.get(0); wipe(1, v); println(x.n); } }",
        &["'x' points to freed memory", "'v'"],
    );
    bad(
        "consumed_in_condition",
        "import std/map { Map, new_map };
         fn add(m: *Map<int, *G>, k: int, x: *G) { if m.insert(k, x) { println(\"new\"); } }
         fn main() { let m = new_map<int, *G>(); let b = g(1); add(m, 1, b); println(b.n); }",
        &["use of moved value 'b'"],
    );
    good(
        "only_own_locals_change",
        "struct Acc { total: int; }
         fn score(x: *G) -> int { let a = new Acc { total: x.n }; let v = new_vec<int>(); v.push(a.total); a.total += v.len; return a.total; }
         impl G { fn bump(self) { self.n += 1; } }
         fn main() { let v = new_vec<*G>(); v.push(g(1)); let x = v.get(0); println(score(x)); x.bump(); println(x.n); for y in v { y.bump(); } println(x.n); }",
        "2\n2\n3\n",
    );
}

#[test]
fn frees_through_parameters() {
    rejected(
        "free_of_alias",
        "struct B { x: int; }\nfn kill(p: *B) { let q = p; free(q); }\nfn main() { let b = new B { x: 1 }; kill(b); println(b.x); }",
        "E0407",
        &["cannot free 'q'", "borrowed from 'p'"],
    );
    good(
        "freed_on_one_path",
        "fn maybe(p: *G, c: bool) { if c { free(p); } }
         fn main() { for i in 0..4 { let b = g(i); maybe(b, i == 0); } println(\"done\"); }",
        "done\n",
    );
    good(
        "function_values",
        r#"fn label(i: int) -> str { if i == 0 { return "zero"; } return f"n-{i}"; }
         fn fixed(i: int) -> str { return "fixed"; }
         fn show(f: fn(int) -> str, i: int) { println(f(i)); f(i); }
         fn main() { show(label, 0); show(label, 1); show(fixed, 2); let f = label; for i in 0..2 { println(f(i)); } }"#,
        "zero\nn-1\nfixed\nzero\nn-1\n",
    );
}

#[test]
fn pointers_in_plain_fields() {
    let head = "struct N { n: int; own next: *N; peer: *N; }
         fn node(n: int) -> *N { return new N { n: n, next: null, peer: null }; }
         fn peer(x: *N) -> *N { return x.peer; }
         fn adopt(a: *N, b: *N) { a.next = b.peer; }";
    rejected(
        "taken_from_a_plain_field",
        &format!("{head}
         fn main() {{ let x = node(1); let b = node(2); let y = x; b.peer = y; let a = node(3); adopt(a, b); println(a.next.n); }}"),
        "E0406",
        &["'adopt' frees or gives away a pointer stored in 'b'", "belongs to 'x'"],
    );
    rejected(
        "returned_from_a_plain_field",
        &format!("{head}
         fn main() {{ let x = node(1); let b = node(2); let y = x; b.peer = y; let p = peer(b); free(x); println(p.n); }}"),
        "E0406",
        &["'p' points to freed memory", "'x' was freed"],
    );
    rejected(
        "taken_from_itself",
        &format!("{head}
         fn main() {{ let a = node(1); let b = a; a.peer = b; adopt(a, a); println(a.n); }}"),
        "E0406",
        &["'adopt' frees or gives away a pointer stored in 'a'"],
    );
    good(
        "literal_in_a_freed_object",
        r#"struct T { tag: str; }
         fn tag(own t: *T) -> str { return t.tag; }
         fn main() { let s = f"s{0}"; s = tag(new T { tag: "u" }); if s.len > 4 { s = s + "y"; } println(s); }"#,
        "u\n",
    );
}

#[test]
fn postconditions_read_values_that_are_alive() {
    good(
        "postcondition_of_owned_parameter",
        r#"fn total(own v: *Vec<int>) -> int ensures result * result >= v.len { let t = 0; for x in v { t += x; } return t; }
         fn text(n: int) -> str ensures f"{result}{n}".len * n >= n { return f"n{n}"; }
         fn main() { let v = new_vec<int>(); v.push(3); v.push(4); println(total(move v), text(3)); }"#,
        "7 n3\n",
    );
    bad(
        "postcondition_of_freed_parameter",
        "fn kill(p: *G) -> int ensures p.n * p.n >= result { let r = p.n; free(p); return r; }
         fn main() { println(kill(g(3))); }",
        &["use after free of 'p'"],
    );
}

#[test]
fn functions_behind_one_pointer_agree_on_strings() {
    // `full` builds a string, so `plain` has to return a copy: the caller of
    // the pointer frees the result of both.
    good(
        "borrowing_and_building_target",
        r#"struct U { own name: str; }
         fn plain(u: *U) -> str { return u.name; }
         fn full(u: *U) -> str { return f"<{u.name}>"; }
         fn main() { let u = new U { name: f"u{1}" }; let f = plain; let n = f(u); u.name = "q"; println(n); f = full; println(f(u)); }"#,
        "u1\n<q>\n",
    );
}

/// Such a struct lives in the stack frame or inside of another object. Freeing
/// it crashed, or damaged the heap without a sign.
#[test]
fn a_struct_stored_by_value_cannot_be_given_away() {
    let head = "struct B { n: int; }\nstruct H { b: B; k: int; }\n\
                impl B { fn close(own self) { println(self.n); } fn kill(self) { free(self); } \
                fn next(own self) -> *B { self.n += 1; return self; } fn get(self) -> int { return self.n; } }\n";
    for (name, body, place) in [
        ("value_closed", "let b = B { n: 4 }; b.close();", "'b'"),
        ("value_freed", "let b = B { n: 4 }; b.kill();", "'b'"),
        ("value_returned", "let b = B { n: 4 }; println(b.next().n);", "'b'"),
        ("inline_field_closed", "let h = new H { b: B { n: 1 }, k: 2 }; h.b.close(); println(h.k);", "'h.b'"),
        ("element_closed", "let a = make B[3]; a[0].close(); println(a.len);", "'a[..]'"),
        ("literal_closed", "B { n: 4 }.close();", "this value"),
    ] {
        rejected(name, &format!("{head}fn main() {{ {body} }}"), "E0406", &[place, "is stored by value", "takes ownership"]);
    }
    runs(
        "heap_struct_closed",
        &format!("{head}fn main() {{ let b = B {{ n: 4 }}; println(b.get()); let p = new B {{ n: 5 }}; let q = p.next(); q.close(); (new B {{ n: 7 }}).close(); }}"),
        "4\n6\n7\n",
    );
}

/// A method called on a struct stored by value may return or keep `self`, which
/// is an address inside of a frame, an object or a buffer.
#[test]
fn the_address_of_a_stored_struct_is_borrowed() {
    let head = "struct X { n: int; }\nstruct B { n: int; q: *X; }\nstruct H { b: B; k: int; p: *B; }\n\
                impl B { fn me(self) -> *B { return self; } fn put(self, h: *H) { h.p = self; } fn set(self, x: *X) { self.q = x; } \
                fn get(self) -> *X { return self.q; } fn bump(self) -> int { self.n += 1; return self.n; } fn plus(self, k: int) -> int { return self.n + k; } }\n\
                fn b(n: int) -> B { return B { n: n, q: null }; }\n\
                fn holder() -> *H { return new H { b: b(1), k: 2, p: null }; }\n\
                fn eat(own h: *H) -> int { return h.k; }\n";
    let local = "borrowed from local";
    let freed = "points to freed memory";
    for (name, code, text) in [
        ("address_returned", "fn f() -> *B { let v = b(4); return v.me(); }\nfn main() { println(f().n); }", local),
        ("address_of_parameter", "fn f(v: B) -> *B { return v.me(); }\nfn main() { println(f(b(4)).n); }", local),
        ("address_of_inline_field", "fn f() -> *B { let h = holder(); return h.b.me(); }\nfn main() { println(f().n); }", local),
        ("address_stored", "fn f(h: *H) { let v = b(4); v.put(h); }\nfn main() { let h = holder(); f(h); }", "does not live long enough"),
        ("address_left_block", "fn main() { let p: *B = null; if true { let v = b(4); p = v.me(); } if p != null { println(p.n); } }", freed),
        ("address_left_iteration", "fn main() { let p: *B = null; for i in 0..3 { let v = b(i); if i == 0 { p = v.me(); } } if p != null { println(p.n); } }", freed),
        ("object_freed", "fn main() { let h = holder(); let p = h.b.me(); free(h); println(p.n); }", freed),
        ("buffer_replaced", "fn main() { let a = make B[3]; let p = a[1].me(); a = make B[1]; println(p.n); }", freed),
        ("field_of_value_freed", "fn main() { let v = b(1); let x = new X { n: 5 }; v.set(x); free(x); let q = v.get(); if q != null { println(q.n); } }", freed),
        ("later_argument_frees", "fn main() { let h = holder(); println(h.b.plus(eat(move h))); }", "before the same expression uses it"),
    ] {
        rejected(name, &format!("{head}{code}"), "E0406", &[text]);
    }
    runs(
        "address_used_in_time",
        &format!("{head}fn part(h: *H) -> *B {{ return h.b.me(); }}\nfn main() {{\n\
            let h = holder(); let p = part(h); println(p.bump(), h.b.n);\n\
            let v = b(1); let q = v.me(); v = b(7); println(q.n, b(3).me().n);\n\
            let a = make B[2]; for i in 0..2 {{ let e = a[i].me(); e.n = i + 5; }} println(a[0].n, a[1].bump());\n\
            v.put(h); println(h.p.bump(), v.n); h.p = null; }}"),
        "2 2\n7 3\n5 7\n8 8\n",
    );
}
