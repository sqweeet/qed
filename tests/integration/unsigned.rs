//! `u64`: its upper half is negative in the registers and in the C code, so
//! every operation that looks at the sign gets its turn on every backend.
use super::backend_audit::check_all;
use super::narrow::{check_c, lines};
use super::prover_audit::{proves, traps, verify};
use qed::prover::VerifyMode;

#[test]
fn u64_behaves_the_same_in_every_backend() {
    check_all("u64_numbers", include_str!("unsigned/numbers.qed"), &lines(include_str!("unsigned/numbers.txt")));
}

#[test]
fn u64_works_in_types_and_calls_to_c() {
    check_c("u64_types", include_str!("unsigned/types.qed"), include_str!("unsigned/types.c"),
        &lines(include_str!("unsigned/types.txt")));
}

/// Programs written before `u64` was a type may use the name.
#[test]
fn a_program_keeps_its_own_u64() {
    check_all("u64_struct", "struct u64 { high: int; low: int; }
fn split(x: int) -> u64 { return u64 { high: x >> 32, low: x & 0xFFFFFFFF }; }
fn main() { let x = split(-1); println(x.high, x.low); }", "-1 4294967295\n");
    check_all("u64_enum", "import std.sort { sort };
enum u64 { A, B }
fn is_a(x: u64) -> bool { return x == u64.A; }
fn id<u64>(x: u64) -> u64 { return x; }
fn next(u64: int) -> int { return u64 + 1; }
fn main() { let a = [3, 1]; sort(a); println(is_a(u64.A), id<str>(\"k\"), next(-9), a); }", "true k -8 [1, 3]\n");
    check_all("u64_function", "fn u64(x: int) -> int { return x * -2; }
fn main() { println(u64(3)); }", "-6\n");
}

#[test]
fn the_prover_knows_the_upper_half_of_u64() {
    proves("u64_ranges", "
fn half(x: u64) -> int ensures result >= 0 { return (x / 2) as int; }
fn bit(x: u64) -> u64 ensures result <= 1 { return x >> 63; }
fn digit(x: u64) -> int ensures result >= 0 && result < 10 { return (x % 10) as int; }
fn next(x: u64) -> u64 requires x < 18446744073709551615 ensures result > x { return x + 1; }
fn around() -> u64 ensures result == 0 { let x: u64 = 18446744073709551615; return x + 1; }
fn gap(a: u64, b: u64) -> u64 requires a > b ensures result > 0 && result <= a { return a - b; }
fn negative(x: u64) -> int requires x >= 9223372036854775808 ensures result < 0 { return x as int; }
fn kept(n: int) -> int requires n >= 0 ensures result == n { return n as u64 as int; }
fn get(a: u64[], i: u64) -> u64 requires i < a.len as u64 { return a[i as int]; }
fn main() {
    let a: u64[] = [1, 18446744073709551614];
    println(half(18446744073709551615), bit(9223372036854775808), digit(18446744073709551615), next(9223372036854775807));
    println(around(), gap(18446744073709551615, 5), negative(18446744073709551615), kept(7), get(a, 1));
}", "9223372036854775807 1 5 9223372036854775808\n0 18446744073709551610 -1 7 18446744073709551614\n");
}

/// None of these holds for every argument, so none may be proven.
#[test]
fn the_prover_does_not_take_u64_for_int() {
    for source in [
        "fn f(x: u64) -> u64 ensures result > x { return x + 1; }",
        "fn f(x: u64) -> u64 ensures result < x { return x - 1; }",
        "fn f(x: u64, y: u64) -> u64 ensures result <= x { return x - y; }",
        "fn f(x: u64) -> int ensures result >= 0 { return x as int; }",
        "fn f(x: u64) -> u64 ensures result >= x { return x << 1; }",
        "fn f(x: u64) -> u64 requires x > 5 ensures result > 10 { return x * 2; }",
        "fn f(x: u64, y: u64) -> u64 requires x > 0 && y > 0 ensures result > 0 { return x * y; }",
        "fn f(x: u64, y: u64) -> u64 requires y > 0 ensures result <= 9223372036854775807 { return x / y; }",
        "fn f(x: int) -> bool ensures result { return x as u64 < 9223372036854775808; }",
        "fn f(x: u64) -> bool ensures result { return x as float < 9223372036854775808.0; }",
        "fn f(x: float) -> bool ensures result { return x as u64 as int >= 0; }",
        "fn f(a: int[], i: u64) -> int requires i as int < a.len { return a[i as int]; }",
        "fn f(x: u64, y: u64) -> u64 { return x / y; }",
    ] {
        let source = format!("{source}\nfn main() {{}}\n");
        let error = verify(&source, VerifyMode::Strict).expect_err(&source);
        assert!(["E0401", "E0402", "E0403", "E0404", "E0405"].contains(&error.code), "{source}{error}");
    }
}

/// The values of a counterexample are those of the type, above `int` as well.
#[test]
fn counterexamples_reach_the_upper_half() {
    for (condition, value) in [
        ("x <= 9223372036854775807", "9223372036854775808"),
        ("x < 18446744073709551615", "18446744073709551615"),
        ("x / 3 < 6148914691236517205", "18446744073709551615"),
    ] {
        let source = format!("fn f(x: u64) {{ prove({condition}); }}\nfn main() {{}}\n");
        let error = verify(&source, VerifyMode::Hybrid).expect_err(condition);
        assert!(error.code == "E0400" && error.to_string().contains(&format!("x = {value}")), "{error}");
    }
}

#[test]
fn u64_checks_that_stay_run() {
    traps("u64_division", "fn rest(x: u64, y: u64) -> u64 { return x % y; }
fn main() { let n = [0]; println(rest(18446744073709551615, 10)); println(rest(5, n[0] as u64)); }", "5\n");
    traps("u64_requires", "fn low(x: u64) -> u64 requires x < 9223372036854775808 { return x; }
fn main() { let n = [7, -1]; println(low(n[0] as u64)); println(low(n[1] as u64)); }", "7\n");
}

#[test]
fn u64_does_not_convert_on_its_own() {
    for (source, code, part) in [
        ("fn main() { let a: u64 = 5; let b: int = a; }", "E0301", "u64"),
        ("fn main() { let a: u64 = 5; let b = 7; println(a + b); }", "E0301", "u64"),
        ("fn main() { let a: u64 = -1; }", "E0301", "-1"),
        ("const A: u64 = 0 - 1;\nfn main() { println(A); }", "E0301", "-1"),
        ("fn main() { let a: int = 9223372036854775808; }", "E0301", "u64"),
        ("fn main() { let a: u32 = 9223372036854775808; }", "E0301", "u64"),
        ("fn main() { println(-9223372036854775809); }", "E0301", "unary '-'"),
        ("const A: u64 = 9223372036854775808;\nfn main() { println(-A); }", "E0301", "unary '-'"),
        ("fn main() { let a: u64 = -9223372036854775808; }", "E0301", "-9223372036854775808"),
        ("fn main() { let a: i32 = -9223372036854775808; }", "E0301", "-9223372036854775808"),
        ("fn main() { let a = 18446744073709551616; }", "E0107", "18446744073709551616"),
        ("fn main() { let a = [1, 2]; let i: u64 = 1; println(a[i]); }", "E0301", "index"),
    ] {
        let error = verify(source, VerifyMode::Hybrid).expect_err(source);
        assert!(error.code == code && error.to_string().contains(part), "{source}\n{error}");
    }
}

/// The result of written numbers is the exact one or an error. It wrapped
/// silently, so that `0 - 9223372036854775808` was a large positive number.
#[test]
fn written_u64_numbers_do_not_wrap() {
    for (value, text) in [
        ("0 - 9223372036854775808", "-9223372036854775808 does not fit in 'u64'"),
        ("0-9223372036854775808", "-9223372036854775808 does not fit in 'u64'"),
        ("-9223372036854775808 - 9223372036854775808", "-9223372036854775808 does not fit in 'u64'"),
        ("9223372036854775808 - 18446744073709551615", "-9223372036854775807 does not fit in 'u64'"),
        ("18446744073709551615 + 1", "18446744073709551616 does not fit in 'u64'"),
        ("1 + (18446744073709551614 + 2)", "18446744073709551616 does not fit in 'u64'"),
        ("18446744073709551615 * 2", "36893488147419103230 does not fit in 'u64'"),
        ("18446744073709551615 * 18446744073709551615", "the result does not fit in 'u64'"),
        ("9223372036854775808 << 1", "18446744073709551616 does not fit in 'u64'"),
    ] {
        for source in [format!("fn main() {{ println({value}); }}"), format!("const A = {value};\nfn main() {{ println(A); }}"),
            format!("fn main() {{ let a: u64 = {value}; println(a); }}")] {
            let error = verify(&source, VerifyMode::Hybrid).expect_err(&source);
            assert!(error.code == "E0301" && error.message.contains(text), "{source}\n{error}");
        }
    }
    let values = [
        ("18446744073709551615 - 1", "18446744073709551614"), ("18446744073709551615 / 2", "9223372036854775807"),
        ("(18446744073709551615 - 9223372036854775808) * 2 + 1", "18446744073709551615"), ("~9223372036854775808", "9223372036854775807"),
        ("18446744073709551615 % 10", "5"), ("18446744073709551615 >> 63", "1"),
        // Named numbers and conversions wrap as every `u64` does.
        ("K + 1", "0"), ("18446744073709551615 as u64 + 1", "0"), ("(5 as u64) - 6", "18446744073709551615"),
    ];
    let consts: String = values.iter().enumerate().map(|(i, (value, _))| format!("const C{i} = {value};\n")).collect();
    let prints: String = values.iter().enumerate().map(|(i, (value, _))| format!("    println({value}, C{i});\n")).collect();
    let expected: String = values.iter().map(|(_, text)| format!("{text} {text}\n")).collect();
    check_all("u64_written", &format!("const K: u64 = 18446744073709551615;\n{consts}fn main() {{\n{prints}}}\n"), &expected);
}

/// `-(-9223372036854775808)` is the first `u64` above the largest `int`. The
/// error said that -9223372036854775808 does not fit, which nobody asked for.
#[test]
fn the_smallest_int_can_be_negated_for_u64() {
    check_all("u64_negated", "const A: u64 = -(-9223372036854775808);
fn main() { let b: u64 = -(-9223372036854775808); println(A, b, b == 9223372036854775808); }\n",
        "9223372036854775808 9223372036854775808 true\n");
}

/// Without the sign the number is a `u64`.
#[test]
fn the_smallest_int_can_be_written() {
    check_all("smallest_int", "const LOW: int = -9223372036854775808;
enum Edge { Low = -9223372036854775808, High = 9223372036854775807 }
fn or_low(x: int = -9223372036854775808) -> int { return x; }
fn name(x: int) -> str {
    return match x { -9223372036854775808 => \"low\", -9223372036854775807..=-1 => \"negative\", _ => \"other\" };
}
fn f(x: int) -> int requires x > -9223372036854775808 ensures result < x { return x - 1; }
fn main() {
    println(LOW, LOW == -9223372036854775807 - 1, or_low(), Edge.Low as int, [- 9223372036854775808, 1]);
    println(name(LOW), name(LOW + 1), name(0), -9223372036854775808 as u64, -9223372036854775808 / 2, f(LOW + 1));
    let x = -9223372036854775808 as float;
    println(x, 0 - 9223372036854775807, 5 + -9223372036854775808);
    for i in 1..=0 step -9223372036854775808 { println(i); }
}", "-9223372036854775808 true -9223372036854775808 -9223372036854775808 [-9223372036854775808, 1]\n\
low negative other 9223372036854775808 -4611686018427387904 -9223372036854775808\n\
-9.223372036854776e+18 -9223372036854775807 -9223372036854775803\n1\n");
}

#[test]
fn text_builders_write_u64() {
    check_all("u64_writers", "import std.json; import std.strbuf;
fn main() {
    let w = json.new_writer();
    w.begin_array();
    for n in [0 as u64, 7, 9223372036854775807, 9223372036854775808, 9999999999999999999, 18446744073709551615] { w.unsigned(n); }
    w.end_array();
    let text = w.to_str();
    println(text);
    let b = strbuf.new_strbuf();
    b.append(\"n=\"); b.append_u64(18446744073709551610); b.append_u64(3);
    println(b.to_str());
}", "[0,7,9223372036854775807,9223372036854775808,9999999999999999999,18446744073709551615]\nn=184467440737095516103\n");
}
