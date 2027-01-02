//! A parameter in `ensures` is the value that the caller passed, also if the
//! postcondition uses a struct, an enum or a tuple as a whole.
use super::backend_audit::check_all;
use super::memory_audit::runs_everywhere;
use super::prover_audit::{refuses, runs, traps, verify};
use super::*;

const TYPES: &str = "struct P { x: int; y: int; }
impl P { fn gy(self) -> int { return self.y; } fn set(self, n: int) { self.y = n; } }
struct Q { p: P; z: int; }
enum E { N, S(int) }
fn y_of(p: P) -> int { return p.y; }
fn snd(p: (int, int)) -> int { return p.1; }
fn len(e: E) -> int { return match e { E.N => 0, E.S(n) => n }; }
fn has(o: Option<int>) -> bool { return o.is_some(); }
";

/// The parameters, the postcondition, a body that changes the parameter, and
/// the arguments. The result is what the claim gave at the entry.
const CHANGES: &[(&str, &str, &str, &str)] = &[
    ("p: P", "y_of(p)", "p.y = 9;", "P { x: 1, y: 2 }"),
    ("p: P", "p.gy()", "p.set(9);", "P { x: 1, y: 2 }"),
    ("p: P", "y_of(p) + p.x + p.gy()", "p = P { x: 7, y: 8 };", "P { x: 1, y: 2 }"),
    ("p: P", "y_of(p)", "let c = fn() { p.y = 9; }; c();", "P { x: 1, y: 2 }"),
    ("p: P", "y_of(p)", "defer p.y = 9;", "P { x: 1, y: 2 }"),
    ("q: Q", "y_of(q.p)", "q.p.set(9);", "Q { p: P { x: 1, y: 2 }, z: 3 }"),
    ("p: (int, int)", "snd(p)", "p.1 = 9;", "(1, 2)"),
    ("e: E", "len(e)", "e = E.N;", "E.S(2)"),
    ("p: P, q: P", "y_of(p) - y_of(q)", "let t = p; p = q; q = t;", "P { x: 1, y: 2 }, P { x: 3, y: 4 }"),
];

#[test]
fn a_postcondition_means_the_values_of_the_caller() {
    for (i, (params, claim, change, args)) in CHANGES.iter().enumerate() {
        let program = |before: &str, after: &str| {
            format!("{TYPES}fn f({params}) -> int ensures result == {claim} {{ {before} {change} {after} }}\nfn main() {{ println(f({args})); }}\n")
        };
        let expected = if params.contains("q: P") { "-2\n" } else if claim.contains("p.x") { "5\n" } else { "2\n" };
        runs_everywhere(&format!("entry_{i}"), &program(&format!("let r = {claim};"), "return r;"), expected);
        // The same claim about the changed value is false. A `defer` changes it
        // after the result is known.
        if !change.starts_with("defer") {
            traps(&format!("entry_false_{i}"), &program("", &format!("return {claim};")), "");
        }
    }
}

#[test]
fn equality_void_functions_and_loops() {
    let source = format!(
        "{TYPES}let g = 0;
fn same(p: P) -> P ensures result == p {{ let r = p; p.y = 0; return r; }}
fn put(p: P) ensures g == y_of(p) {{ g = p.y; p.y = 0; }}
fn sum(o: Option<int>) -> int requires has(o) ensures has(o) {{
    let n = 0;
    while let Some(v) = o {{ n += v; o = if v > 0 {{ Some(v - 1) }} else {{ None }}; }}
    return n;
}}
fn main() {{ println(same(P {{ x: 1, y: 2 }}).y); put(P {{ x: 1, y: 5 }}); println(g, sum(Some(3))); }}\n"
    );
    runs_everywhere("entry_more", &source, "2\n5 6\n");
    let changed = format!("{TYPES}fn f(p: P) -> P ensures result == p {{ p.y = 0; return p; }}\nfn main() {{ println(f(P {{ x: 9, y: 9 }})); }}\n");
    traps("entry_equal", &changed, "");
}

/// What `requires` says about a parameter holds in `ensures`.
#[test]
fn the_prover_keeps_what_it_knows_about_the_value() {
    let q = "fn q(p: P) -> int requires p.y != 0 ensures result == 1 { return 1; }\n";
    for (i, change) in ["p.y = 0;", "p.set(0);", "p = P { x: 0, y: 0 };"].iter().enumerate() {
        let source = format!("{TYPES}{q}fn f(p: P) -> int requires p.y != 0 ensures q(p) == 1 {{ {change} return 1; }}\nfn main() {{ println(f(P {{ x: 9, y: 3 }})); }}\n");
        // The call is proven to be allowed. Its result is a check at runtime:
        // a postcondition does not use what a called function promises.
        let report = verify(&source, VerifyMode::Hybrid).unwrap_or_else(|e| panic!("{change} {e}"));
        let text = report.format_text("main.qed");
        assert_eq!(report.runtime_count(), 1, "{change} {text}");
        assert!(text.contains("[RUNTIME] f: ensures (q(p) == 1)"), "{change} {text}");
        runs(&format!("entry_known_{i}"), &source, "1\n");
    }
}

const OWNER: &str = "struct O { own s: str; own k: int[]; n: int; }
fn mk(n: int) -> O { return O { s: f\"s{n}\", k: [n, 2], n: n }; }
fn size(o: O) -> int { return o.k.len + o.s.len; }
fn num(o: O) -> int { return o.n; }
fn eat(own o: O) -> int { return o.n; }
";

/// The copy frees nothing.
#[test]
fn parameters_that_own_memory_stay_whole() {
    let source = format!(
        "{OWNER}fn a(o: O) -> int ensures result == size(o) {{ return size(o); }}
fn b(o: O) -> int ensures result == num(o) {{ let r = o.n; o.n = 9; return r; }}
fn c(own o: O) -> int ensures result == size(o) {{ return size(o); }}
fn d(own o: O) -> O ensures size(result) == size(o) {{ return o; }}
fn e(own o: O) -> int ensures result == o.n {{ let r = o.n; o = mk(100); return r + eat(o) - 100; }}
fn main() {{ let o = mk(1); println(a(o), b(o), o.s, o.n, c(mk(1)), d(mk(1)).k, e(mk(3))); }}\n"
    );
    runs_everywhere("entry_owner", &source, "4 1 s1 1 4 [1, 2] 3\n");
}

/// Nothing keeps what the body has freed or given away.
#[test]
fn released_parts_are_not_read() {
    for body in [
        "let r = size(o); o = mk(100); return r;",
        "let r = size(o); o.k = [1, 2, 3, 4]; return r;",
        "let r = size(o); eat(o); return r;",
        "let r = size(o); let s = move o.s; return r;",
    ] {
        let source = format!("{OWNER}fn f(own o: O) -> int ensures result == size(o) {{ {body} }}\nfn main() {{ println(f(mk(1))); }}\n");
        let error = compile_error(&source);
        assert_eq!(error.code, "E0406", "{body}: {error}");
        assert!(error.hint.as_deref().is_some_and(|h| h.contains("the value that the caller passed")), "{body}: {error}");
    }
}

/// A tuple owns its members, so making one of an outer object frees it.
#[test]
fn a_tuple_takes_an_object_of_the_caller() {
    let two = "struct K { n: int; }\nfn two(k: *K) -> bool { let t = (1, k); return t.1.n > 0; }\n";
    let main = "fn main() { let k = new K { n: 2 }; println(f(k)); println(k.n); }\n";
    let in_contract = format!("{two}fn f(k: *K) -> int requires two(k) {{ return k.n; }}\n{main}");
    let error = verify(&in_contract, qed::prover::VerifyMode::Hybrid).expect_err("a contract");
    assert_eq!(error.code, "E0411", "{error}");
    assert!(error.to_string().contains("into a tuple, which owns and frees it"), "{error}");
    let in_body = format!("{two}fn f(k: *K) -> bool {{ return two(k); }}\n{main}");
    assert_eq!(compile_error(&in_body).code, "E0406");
}

fn compile_error(source: &str) -> qed::diagnostics::CompileError {
    let dir = TestDir(temp_test_dir("entry_values"));
    let entry = dir.0.join("main.qed");
    fs::write(&entry, source).unwrap();
    qed::compile_to_binary(&entry, &bin_path(&dir.0, "app"), &BuildOptions::default()).expect_err(source)
}

const TEXT: &str = "struct P { own s: str; n: int; }\n";

/// The length of a text is a number: it can be named after the text is gone.
#[test]
fn a_length_outlives_its_text() {
    let source = format!(
        "{TEXT}struct S {{ p: P; t: (int, str); }}
fn eat(own s: str) {{ }}
fn a(own p: P) -> int ensures result == p.s.len {{ let r = 0; for c in p.s {{ r += 1; }} p.s = \"xyz\" + \"q\"; return r; }}
fn b(own s: str) -> int ensures result == s.len {{ let r = 0; for c in s {{ r += 1; }} s = \"xyz\" + \"q\"; return r; }}
fn c(own s: str) -> int ensures result == s.len {{ let r = 0; for c in s {{ r += 1; }} eat(s); return r; }}
fn d(own p: P) -> str ensures result.len == p.s.len {{ return move p.s; }}
fn e(own q: S) -> int ensures result == q.p.s.len + q.t.1.len {{ let r = 0; for c in q.p.s {{ r += 1; }} for c in q.t.1 {{ r += 1; }} q.p.s = \"wxyz\" + \"1\"; q.t = (1, \"u\" + \"vw\"); return r; }}
fn f(s: str) -> int ensures s == null || result == s.len {{ let r = 0; if s != null {{ r = s.len; }} s = \"abcd\"; return r; }}
fn mk() -> P {{ return P {{ s: \"a\" + \"b\", n: 1 }}; }}
fn main() {{ println(a(mk()), b(\"c\" + \"de\"), c(\"c\" + \"de\"), d(mk()), e(S {{ p: mk(), t: (1, \"c\" + \"\") }}), f(null), f(\"abc\")); }}\n"
    );
    runs_everywhere("entry_text", &source, "2 3 3 ab 3 0 3\n");
}

/// Strict mode took the length of the new text for the one of the caller.
#[test]
fn a_new_text_does_not_prove_a_claim_about_the_old_one() {
    for (params, body, args) in [
        ("own p: P", "ensures result == p.s.len { p.s = \"xyz\" + \"q\"; return p.s.len; }", "P { s: \"a\" + \"b\", n: 1 }"),
        ("own s: str", "ensures result == s.len { s = \"xyz\" + \"q\"; return s.len; }", "\"a\" + \"b\""),
    ] {
        let source = format!("{TEXT}fn f({params}) -> int {body}\nfn main() {{ println(f({args})); }}\n");
        refuses("entry_new_text", "E0401", &source);
    }
}

/// What `ensures` says about a parameter is about the value of the caller, also
/// for an inline array in a struct and for a number above the largest `int`.
#[test]
fn entry_values_of_inline_arrays_and_u64() {
    check_all("entry_array", "extern struct H { data: int[2]; }
fn next(h: H) -> H ensures result.data[0] == h.data[0] + 1 { h.data[0] += 1; return h; }
fn half(x: u64) -> u64 ensures result * 2 <= x { x = x / 2; return x; }
fn main() {
    println(next(H { data: [7, 8] }).data[0]);
    let big: u64 = 18446744073709551615;
    println(half(big));
}", "8\n9223372036854775807\n");
}
