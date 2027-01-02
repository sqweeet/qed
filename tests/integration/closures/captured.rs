//! A closure that calls another one, which it finds in a variable around it.
//!
//! If that variable never changes, the call reaches exactly this closure. Else
//! it may reach every closure of the type.

use super::super::memory_audit::rejected;
use super::good;

#[test]
fn a_call_of_a_captured_closure_reaches_only_that_one() {
    let cases = [
        (r#"fn main() { let s = "a"; let r = fn() -> int { return s.len; }; let mid = fn() -> int { let deep = fn() -> int { s = s + f"{r()}"; return s.len; }; return deep() + r(); }; println(mid(), mid()); println(s); }"#, "4 6\na12\n"),
        (r#"fn go<T>(x: T) -> str { let s = f"{x}"; let r = fn() -> int { return s.len; }; let g = fn() -> int { s = s + f"{r()}{x}"; return r(); }; g(); g(); return s; } fn main() { println(go(5), go("z")); }"#, "51535 z1z3z\n"),
        (r#"fn main() { let s = "a"; for i in 0..3 { let r = fn() -> int { return s.len + i; }; let g = fn() -> int { s = s + f"{r()}"; return 0; }; g(); g(); } println(s); }"#, "a124578\n"),
        (r#"fn main() { let log = ""; let t = f"t{1}"; let name = move fn() -> str { return t + "!"; }; let add = fn(x: int) { log = log + name() + f"{x}"; }; add(1); add(2); println(log); }"#, "t1!1t1!2\n"),
        (r#"fn main() { let s = "a"; let k = 2; let r = fn(n: int) -> int { if n == 0 { return s.len; } return r(n - 1) + k; }; let g = fn() -> int { s = s + f"{r(2)}"; return 1; }; g(); g(); println(s); }"#, "a56\n"),
        (r#"fn main() { let s = "ab"; let r = fn() -> int { return s.len; }; let both = move fn() -> int { let q = r; return q() + r(); }; println(both()); }"#, "4\n"),
    ];
    for (index, (program, expected)) in cases.iter().enumerate() {
        good(&format!("closure_captured_{index}"), program, expected);
    }
}

/// These replace the string while it is read, or may do so.
#[test]
fn a_captured_closure_that_frees_the_string_is_refused() {
    let cases = [
        r#"fn main() { let s = f"a{1}"; let w = fn() -> int { s = f"b{2}"; return 1; }; let g = fn() -> int { s = s + f"{w()}"; return s.len; }; println(g()); println(s); }"#,
        r#"fn main() { let s = f"a{1}"; let r = fn() -> int { return s.len; }; let w = fn() -> int { s = f"b{2}"; return 1; }; let g = fn() -> int { s = s + f"{r()}"; return s.len; }; r = w; println(g()); println(s); }"#,
        r#"fn main() { let s = f"a{1}"; let r = fn() -> int { return s.len; }; let w = fn() -> int { s = f"b{2}"; return 1; }; let g = fn() -> int { let r = w; s = s + f"{r()}"; return s.len; }; println(g()); println(s); r(); }"#,
        r#"fn main() { let s = f"a{1}"; let r = fn() -> int { return s.len; }; { let r = fn() -> int { s = f"c{3}"; return 2; }; let g = fn() -> int { s = s + f"{r()}"; return 1; }; g(); } r(); println(s); }"#,
        r#"fn main() { let s = f"a{1}"; let w = fn() -> int { let inner = fn() -> int { s = f"d{4}"; return 1; }; return inner(); }; let g = fn() -> int { s = s + f"{w()}"; return 1; }; println(g()); println(s); }"#,
        r#"fn main() { let s = f"a{1}"; let r = fn() -> int { return s.len; }; let g = fn(r: closure() -> int) -> int { s = s + f"{r()}"; return 1; }; g(fn() -> int { s = f"e{5}"; return 1; }); r(); println(s); }"#,
        r#"fn mk() -> closure() -> int { let s = f"x{1}"; let r = fn() -> int { return s.len; }; return move fn() -> int { return r(); }; } fn main() { let f = mk(); println(f()); }"#,
        r#"fn main() { let s = f"a{1}"; let r = fn() -> int { return s.len; }; let t = move r; let g = fn() -> int { return r(); }; println(g(), t()); }"#,
    ];
    for (index, program) in cases.iter().enumerate() {
        rejected(&format!("closure_captured_bad_{index}"), program, "E0406", &[]);
    }
}
