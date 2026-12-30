use super::*;

fn strict_program(name: &str, source: &str, expected: &str) {
    let dir = TestDir(temp_test_dir(name));
    let entry = dir.0.join("main.qed");
    fs::write(&entry, source).unwrap();
    let report = qed::verify_file(&entry, VerifyMode::Strict, true).unwrap();
    assert_eq!(report.runtime_count(), 0);
    for enabled in [false, true] {
        let opts = BuildOptions {
            verify_mode: Some(VerifyMode::Strict),
            opt: OptConfig { enabled },
            ..Default::default()
        };
        let result = compile_and_run(&dir.0, "main.qed", opts);
        assert_eq!((result.0, result.1.as_str()), (0, expected), "opt={enabled}");
    }
}

#[test]
fn guarded_machine_differences_stay_nonzero() {
    strict_program("wrap_div", r#"
fn divide(ms: int) -> int requires ms != 0 { return 1000 / ms; }
fn fps(frames: int, now: int, start: int) -> int {
    let elapsed = now - start;
    if elapsed >= 1000 {
        return (frames * 1000 + elapsed / 2) / elapsed;
    }
    return 0;
}
fn positive(a: int, b: int) -> int {
    let d = a - b;
    if d <= 0 { return 0; }
    prove(d != 0);
    return divide(d);
}
fn rem(a: int, b: int) -> int {
    if a == b { return 0; }
    return 1000 % (a - b);
}
fn repeated(a: int, b: int) -> int {
    if 0 != a - b { return 1000 / (a - b); }
    return 0;
}
fn byte_div(a: u8, b: u8) -> u8 {
    let d = a - b;
    if d == (0 as u8) { return a; }
    return a / d;
}
fn main() -> int {
    let hi = 9223372036854775807;
    let lo = -9223372036854775807 - 1;
    println(fps(150, 3000, 500), fps(1, 300, 700), fps(8, 0, 0));
    println(positive(lo, hi), positive(hi, lo), positive(3, 3));
    println(repeated(lo, hi), repeated(hi, lo), rem(6, 3), rem(1, 1));
    println(byte_div(255 as u8, 254 as u8), byte_div(2 as u8, 4 as u8), byte_div(5 as u8, 5 as u8));
    return 0;
}
"#, "60 0 0\n1000 0 0\n1000 -1000 1 0\n255 0 5\n");
}

#[test]
fn loop_exits_and_wrapping_bytes_cannot_hide_zero_divisors() {
    let dir = TestDir(temp_test_dir("div_exits"));
    let entry = dir.0.join("main.qed");
    for body in [
        "while a - b == 0 { break; } return 1 / (a - b);",
        "for (let i = 0; a - b == 0; i += 1) { if a > 0 { break; } } return 1 / (a - b);",
        "let c = new Cell { n: 0 }; while reset(c, a) {} return 1 / (c.n - a);",
        "let c = new Cell { n: 0 }; for (let i = 0; reset(c, a); i += 1) {} return 1 / (c.n - a);",
        "let n = 1; if b > 0 { if x+x == x-x { n = 0; } } if x != x-x { return 1/n; } return 2;",
        "return (x / (x - x)) as int;",
    ] {
        let src = format!(r#"
struct Cell {{ n: int }}
fn reset(c: *Cell, n: int) -> bool {{ c.n = n; return false; }}
fn f(a: int, b: int, x: u8) -> int {{ {body} }}
fn main() -> int {{ println(f(3, 3, 128 as u8)); return 0; }}
"#);
        fs::write(&entry, src).unwrap();
        let err = qed::verify_file(&entry, VerifyMode::Strict, true).unwrap_err();
        assert_eq!(err.code, "E0404", "{body}");
        // A definitely zero divisor can be rejected at compile time in
        // hybrid mode too. Other cases must still trap at the division.
        match qed::verify_file(&entry, VerifyMode::Hybrid, true) {
            Err(err) => assert_eq!(err.code, "E0404", "{body}"),
            Ok(report) => {
                assert!(report.runtime_count() > 0, "{body}");
                let (status, output, err) = compile_and_watch(&dir.0, "main.qed", BuildOptions::default());
                assert_eq!(status, 1, "{body}");
                assert!(output.is_empty() && err.contains("division by zero"), "{body}: {output}{err}");
            }
        }
    }
}

#[test]
fn subtraction_checks_do_not_confuse_mathematical_and_machine_signs() {
    let dir = TestDir(temp_test_dir("wrap_negatives"));
    let entry = dir.0.join("main.qed");
    for (body, code) in [
        ("if a > b { prove(a - b > 0); } return 0;", "E0400"),
        ("if a < b { prove(a - b < 0); } return 0;", "E0400"),
        ("let d = a-b; if d >= 0 { return 1/d; } return 0;", "E0404"),
        ("let d = a-b; if d != 0 { d -= 1; return 1/d; } return 0;", "E0404"),
        ("return 1 / (a - b);", "E0404"),
    ] {
        let src = format!("fn bad(a: int, b: int) -> int {{ {body} }}\nfn main() -> int {{ return bad(3, 3); }}");
        fs::write(&entry, src).unwrap();
        let err = qed::verify_file(&entry, VerifyMode::Strict, true).unwrap_err();
        assert_eq!(err.code, code, "{body}");
    }
    let (status, output, err) = compile_and_watch(&dir.0, "main.qed", BuildOptions::default());
    assert_eq!(status, 1);
    assert!(output.is_empty() && err.contains("division by zero"), "{output}{err}");
}

#[test]
fn nested_joins_retain_inner_guards_and_correlations() {
    strict_program("nested_ranges", r#"
fn run(n: int) -> int requires n > 0 && n <= 8388608 { return n; }
fn pair(x: int, y: int) -> int requires x + y == 10 { return x; }
fn choose(outer: int, inner: int) -> int {
    let x = 1;
    let y = 9;
    if outer > 0 {
        if inner < 0 { x = 4; y = 6; }
        else { x = 8; y = 2; }
    }
    return pair(x, y);
}
fn guard(flag: bool, n: int) -> int {
    if flag {
        if n <= 0 || n > 3 { return 0; }
    } else {
        if n != 2 { return 0; }
    }
    return run(n);
}
fn main(argc: int, argv: *str) -> int {
    let count = 2097152;
    if argc > 1 {
        if argv[1] == "--stress" { count = 8388608; }
    }
    println(run(count), choose(0, 0), choose(1, -1), choose(1, 1));
    println(guard(true, 3), guard(false, 2), guard(true, 0), guard(false, 4));
    return 0;
}
"#, "2097152 1 4 8\n3 2 0 0\n");
}

#[test]
fn nested_range_after_argument_parsing_checks_both_bounds() {
    // The argument parser and nested assignment yield 45 paths, so testing
    // both range violations at once would exceed the solver's 64 clauses.
    let dir = TestDir(temp_test_dir("nested_cli"));
    let entry = dir.0.join("main.qed");
    for count in [8388608, 8388609, 0] {
        let src = format!(r#"
import std.str as text;
fn run(n: int, limit: int) -> int requires n > 0 && n <= 8388608 {{ return limit; }}
fn main(argc: int, argv: *str) -> int {{
    let stress = argc > 1 && argv[1] == "--stress";
    let next = 1;
    if stress {{ next = 2; }}
    let limit = 0;
    if argc > next {{
        if argc == next + 2 && argv[next] == "--frames" {{ limit = text.to_int(argv[next + 1]); }}
        if limit <= 0 {{ return 2; }}
    }}
    let n = 2097152;
    if argc > 1 {{
        if argv[1] == "--stress" {{ n = {count}; }}
    }}
    return run(n, limit);
}}
"#);
        fs::write(&entry, src).unwrap();
        let report = qed::verify_file(&entry, VerifyMode::Strict, true);
        if count == 8388608 {
            assert_eq!(report.unwrap().runtime_count(), 0);
        } else {
            assert_eq!(report.unwrap_err().code, "E0402", "count={count}");
        }
    }
}

#[test]
fn nested_joins_reject_a_bad_arm_and_forget_overwritten_values() {
    let dir = TestDir(temp_test_dir("nested_invalid"));
    let entry = dir.0.join("main.qed");
    for body in [
        "if a > 0 { if b > 0 { n = 4; } else { n = 2; } }",
        "if a > 0 { if b > 0 { n = 2; } else { n = 0; } }",
        "if a > 0 { n = 4; } else { n = 4; }",
    ] {
        let src = format!(r#"
fn take(n: int) -> int requires n >= 1 && n <= 3 {{ return n; }}
fn bad(a: int, b: int) -> int {{
    let n = 1;
    {body}
    return take(n);
}}
fn main() -> int {{ return bad(1, 2); }}
"#);
        fs::write(&entry, src).unwrap();
        let err = qed::verify_file(&entry, VerifyMode::Strict, true).unwrap_err();
        assert_eq!(err.code, "E0402", "{body}");
    }
}
