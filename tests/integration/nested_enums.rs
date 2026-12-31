//! A `match` that looks inside takes no arm for a number that is no variant:
//! the arm it took before read the payload of another variant.
//! `tests/matches.py` does the same with random patterns and values.
use super::*;
use super::backend_audit::modes;
use super::narrow::check_c;
use super::prover_audit::{proves, refuses, runs};

/// Zeroed memory holds no variant of `C`.
const HEAD: &str = r#"
import std/os;
enum C { R = 1, G, B }
enum D { X = 1, Y }
enum E2 { K(C), L(int) }
enum T { A((C, str)), B(str) }
struct P { x: int; }
fn odd() -> C { let a = make C[2]; return a[1]; }
fn odd_d() -> D { let a = make D[2]; return a[1]; }
fn say(s: str) -> str { return s + "!"; }
"#;

/// The program prints `1` and stops at the match, in every mode.
fn stops(name: &str, source: &str) {
    let dir = TestDir(temp_test_dir(name));
    fs::write(dir.0.join("main.qed"), format!("{HEAD}{source}")).unwrap();
    for (mode, opts) in modes() {
        let (code, out) = compile_and_run(&dir.0, "main.qed", opts);
        let (before, after) = out.split_once("RUNTIME CONTRACT VIOLATION").unwrap_or((&out, ""));
        assert!(code != 0 && before == "1\n" && after.contains("not one of the variants"), "{name}, {mode}: {code} {out}");
    }
    refuses(name, "E0319", &format!("{HEAD}{source}"));
}

#[test]
fn no_arm_takes_a_number_that_is_no_variant() {
    let programs = [
        ("nested_err", r#"
fn f(r: Result<C, str>) -> str { return match r { Ok(C.R) => "r", Ok(C.G) => "g", Ok(C.B) => "b", Err(e) => e }; }
fn main() { println(1); println(f(Ok(odd()))); }"#),
        ("nested_pointer", r#"
fn main() {
    let r: Result<C, *P> = Ok(odd());
    println(1);
    match r { Ok(C.R) => { println("r"); } Ok(C.G) => { println("g"); } Ok(C.B) => { println("b"); } Err(p) => { p.x = 4; } }
}"#),
        ("nested_none", r#"
fn main() { let o = Some(odd()); println(1); println(match o { Some(C.R) => "r", Some(C.G | C.B) => "gb", None => "none" }); }"#),
        ("nested_first_none", r#"
fn main() { let o = Some(odd()); println(1); println(match o { None => "none", Some(C.R) => "r", Some(C.G) => "g", Some(C.B) => "b" }); }"#),
        ("nested_middle", r#"
fn main() {
    let o = E2.K(odd());
    println(1);
    match o { E2.K(C.R) => { println("r"); } E2.L(4) => { println(4); } E2.K(C.G) => { println("g"); } E2.K(C.B) => { println("b"); } E2.L(n) => { println("L", n); } }
}"#),
        // The last arm names two variants, and the first of them is no enum.
        ("nested_or", r#"
fn main() { let o = Some(odd()); println(1); println(match o { Some(C.R) => "r", Some(C.B) => "b", None | Some(C.G) => "rest" }); }"#),
        ("nested_deep", r#"
fn main() {
    let o: Option<Result<(int, C), str>> = Some(Ok((3, odd())));
    println(1);
    println(match o { Some(Ok((_, C.R))) => "r", Some(Ok((0..=9, C.G))) => "few", Some(Ok((_, C.G | C.B))) => "gb", None => "none", Some(Err(e)) => e });
}"#),
        ("nested_tuple", r#"
fn f(t: (bool, C)) -> int { return match t { (true, C.R) => 2, (_, C.G) => 3, (_, C.B) => 4, (false, _) => 5 }; }
fn main() { println(1); println(f((os.args().len == 0, odd()))); }"#),
        ("nested_parts", r#"
fn main() { let c = odd(); println(1); match (c, 7) { (C.R, 0) => { println(2); } (C.R | C.G, _) => { println(3); } (C.B, n) => { println(n); } } }"#),
        ("nested_two", r#"
fn main() { let (c, d) = (odd(), odd_d()); println(1); println(match (c, d) { (C.R | C.G, _) => 2, (_, D.X | D.Y) => 3, (C.B, _) => 4 }); }"#),
        ("nested_same", r#"
fn f(a: C, b: C) -> str { return match (a, b) { (C.R, _) => "r", (_, C.R) => "gr", (C.G | C.B, C.G | C.B) => "rest" }; }
fn main() { println(1); println(f(C.G, odd())); }"#),
        ("nested_moved", r#"
fn f(own t: T) -> str { return match move t { T.A((C.R, s)) => s, T.A((C.G | C.B, _)) => "gb", T.B(s) => s }; }
fn main() { println(1); println(f(T.A((odd(), say("d"))))); }"#),
        ("nested_in_loop", r#"
fn f(o: Option<C>) -> int { return match o { Some(C.R) => 1, Some(C.G) => 2, Some(C.B) => 3, None => 0 }; }
fn main() { let a = make C[3]; a[0] = C.R; let sum = 0; for c in a { sum += f(Some(c)); if sum == 1 { println(sum); } } println(sum); }"#),
    ];
    for (name, source) in programs {
        stops(name, source);
    }
}

/// The arms take the number themselves, or no value holds one.
#[test]
fn nested_enums_without_a_doubt_need_no_check() {
    let source = r#"
fn f(o: Option<C>) -> int { return match o { Some(C.R) => 1, Some(_) => 2, None => 0 }; }
fn g(o: Option<C>) -> int { return match o { Some(C.R) => 1, Some(C.G) => 2, Some(C.B) => 3, None => 0, _ => 9 }; }
fn h(o: Option<C>) -> int { let Some(C.R) = o else { return 0; }; return 1; }
fn i(o: Option<C>) -> int { if let Some(C.R) = o { return 1; } else if let Some(C.G) = o { return 2; } else { return 3; } }
fn j(c: C, d: D) -> int { return match (c, d) { (C.R | C.G, _) => 1, (_, D.X | D.Y) => 2, (_, _) => 3 }; }
fn main() {
    println(f(Some(C.R)), f(Some(odd())), f(None), g(Some(C.B)), g(Some(odd())), g(None));
    println(h(Some(C.R)), h(Some(odd())), i(Some(C.G)), i(Some(odd())), i(None), j(odd(), D.X), j(odd(), odd_d()));
}
"#;
    proves("nested_wildcards", &format!("{HEAD}{source}"), "1 2 0 3 9 0\n1 0 2 3 3 2 3\n");
    // `D` holds a variant, so only `C` is in doubt, and `(_, D.X | D.Y)` takes it.
    let source = r#"
fn j(c: C, d: D) -> int { return match (c, d) { (C.R | C.G, _) => 1, (_, D.X | D.Y) => 2, (C.B, _) => 3 }; }
fn main() { println(j(odd(), D.X), j(C.R, D.Y)); }
"#;
    let head = HEAD.replace("fn odd_d() -> D { let a = make D[2]; return a[1]; }", "");
    proves("nested_one_open", &format!("{head}{source}"), "2 1\n");
    let source = r#"
enum Kind { Num, Word, End }
fn say(s: str) -> str { return s + "!"; }
fn f(own r: Result<(Kind, str), str>) -> str {
    return match move r { Ok((Kind.Num, s)) => s, Ok((Kind.Word, s)) => s, Ok((Kind.End, _)) => "end", Err(e) => e };
}
fn main() {
    let zeroed = make Kind[1];
    println(f(Ok((Kind.Num, say("a")))), f(Ok((Kind.End, say("b")))), f(Err(say("c"))), f(Ok((zeroed[0], say("d")))));
}
"#;
    proves("nested_closed", source, "a! end c! d!\n");
}

/// The last arm cannot take the value, but it only gets one that C made up.
#[test]
fn a_value_from_c_is_no_error_before_the_program_runs() {
    let source = r#"
enum C { R, G, B }
extern fn right() -> C;
fn main() {
    let t = (true, right());
    println(match t { (true, C.R) => 2, (_, C.G) => 3, (_, C.B) => 4, (false, _) => 5 });
    println(match (1, right()) { (1, C.R | C.G) => 2, (_, C.B) => 3, (0, _) => 4, (_, C.R | C.G) => 5 });
}
"#;
    check_c("nested_from_c", source, "int right(void) { return 2; }", "4\n3\n");
    refuses("nested_from_c", "E0319", source);
}

/// C may put any number into a `bool`. All but zero count as `true`.
#[test]
fn a_bool_inside_a_pattern_is_true_or_false() {
    let source = r#"
fn f(r: Result<bool, str>) -> str { return match r { Ok(true) => "yes", Ok(false) => "no", Err(e) => e }; }
fn g(r: Result<bool, str>) -> str { return match r { Ok(false) => "no", Ok(true) => "yes", Err(e) => e }; }
fn main() {
    let raw = new u8[16];
    raw[0] = 6;
    let b = raw as ptr as *bool;
    println(f(Ok(b[0])), g(Ok(b[0])), f(Ok(b[1])), g(Ok(b[1])), f(Err("e")));
}
"#;
    runs("nested_bool", source, "yes yes no no e\n");
}
