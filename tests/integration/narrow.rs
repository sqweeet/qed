//! `i8`, `i16`, `u16`, `i32`, `u32` and `f32` as ordinary types. The programs
//! and what they print are in `narrow/`.
use super::backend_audit::{check_all, modes};
use super::prover_audit::{proves, verify};
use super::*;

/// Runs the program with C code from gcc or clang in every mode.
pub(crate) fn check_c(name: &str, source: &str, c: &str, expected: &str) {
    let dir = temp_test_dir(name);
    fs::write(dir.join("main.qed"), source).unwrap();
    fs::write(dir.join("native.c"), c).unwrap();
    for (mode, mut opts) in modes() {
        opts.extra_c_files = vec![dir.join("native.c")];
        let actual = compile_and_run(&dir, "main.qed", opts);
        assert_eq!(actual, (0, expected.into()), "{mode}");
    }
    let _ = fs::remove_dir_all(&dir);
}

/// Text from `narrow/`. Git may give it the line ends of the system.
pub(crate) fn lines(text: &str) -> String {
    text.replace("\r\n", "\n")
}

#[test]
fn an_enum_is_an_int_for_c() {
    check_c("narrow_c_enums", include_str!("narrow/c_enums.qed"), include_str!("narrow/c_enums.c"),
        &lines(include_str!("narrow/c_enums.txt")));
}

#[test]
fn narrow_numbers_behave_the_same_in_every_backend() {
    check_all("narrow_numbers", include_str!("narrow/numbers.qed"), &lines(include_str!("narrow/numbers.txt")));
}

#[test]
fn narrow_numbers_work_in_structs_enums_lists_and_maps() {
    check_all("narrow_types", include_str!("narrow/types.qed"), &lines(include_str!("narrow/types.txt")));
}

#[test]
fn slices_own_enums_with_narrow_and_owning_payloads() {
    check_all("narrow_enums", include_str!("narrow/enums.qed"), &lines(include_str!("narrow/enums.txt")));
}

#[test]
fn tuples_hold_and_match_narrow_numbers() {
    check_all("narrow_tuples", include_str!("narrow/tuples.qed"), &lines(include_str!("narrow/tuples.txt")));
}

/// A float literal takes the type that the other arguments ask for.
#[test]
fn literals_follow_the_inferred_type() {
    check_all("narrow_inference", "struct Pair<T> { a: T; b: T; }
fn larger<T>(a: T, b: T) -> T { if a > b { return a; } return b; }
fn main() {
    let x: f32 = 0.1;
    let y: i16 = -3;
    let p = new Pair { a: 0.7, b: x };
    println(larger(x, 0.3), larger(-0.5, x), larger(-4, y), p.a, larger(1.5, 2.5));
    let z: f32 = larger(0.1, 0.2);
    println(z as float == 0.2, z);
}", "0.3 0.1 -3 0.7 2.5\nfalse 0.2\n");
}

#[test]
fn every_number_type_can_be_sorted() {
    check_all("narrow_sort", include_str!("narrow/sort.qed"), &lines(include_str!("narrow/sort.txt")));
}

#[test]
fn narrow_numbers_cross_the_c_boundary_both_ways() {
    check_c("narrow_ffi", include_str!("narrow/ffi.qed"), include_str!("narrow/ffi.c"),
        &lines(include_str!("narrow/ffi.txt")));
}

/// A function value may have narrow parameters. This was `E0301` as long as
/// `i32` existed only in the signature of an `extern fn`.
#[test]
fn a_function_value_takes_narrow_parameters() {
    check_all("narrow_callback", "fn each(f: fn(i32) -> void) { f(-7); f(8 - 1); }
fn show(x: i32) { println(x); }
fn main() { each(show); }", "-7\n7\n");
}

#[test]
fn a_type_of_the_module_keeps_its_name() {
    let dir = temp_test_dir("narrow_names");
    fs::write(dir.join("shapes.qed"), "struct f32 { x: int; }\nfn made(x: int) -> f32 { return f32 { x: x }; }\n").unwrap();
    fs::write(dir.join("main.qed"), "import shapes { f32, made };
struct i8 { v: int; }
enum u16 { A, B }
fn main() {
    let a: i8 = i8 { v: 300 };
    let b: u16 = u16.B;
    let c: f32 = made(4);
    let i32 = 5;
    let d: i16 = 7;
    println(a.v, b == u16.B, c.x, i32, d);
}").unwrap();
    assert_eq!(compile_and_run(&dir, "main.qed", BuildOptions::default()), (0, "300 true 4 5 7\n".into()));
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn the_prover_knows_ranges_and_wrapping() {
    proves("narrow_ranges", "
fn wide(x: i32) -> int ensures result >= -2147483648 && result <= 2147483647 { return x as int; }
fn sum(x: u16, y: i8) -> int ensures result >= -128 && result <= 65662 { return x as int + y as int; }
fn next(x: i8) -> i8 requires x < 100 ensures result == x + 1 { return x + 1; }
fn size(x: i8) -> int requires x > -128 ensures result >= 0 { let y = -x; if y >= 0 { return y as int; } return x as int; }
fn byte(x: int) -> u8 requires x >= 0 && x <= 255 ensures result as int == x { return x as u8; }
fn wrapped(x: i16) -> i16 requires x == 32767 ensures result == -32768 { return x + 1; }
fn get(a: int[], i: u8) -> int requires a.len == 256 { return a[i as int]; }
fn main() { println(wide(-3), sum(65535, 127), next(5), size(-7), byte(200), wrapped(32767)); }
", "-3 65662 6 7 200 -32768\n");
}

/// None of these holds for every argument, so none may be proven.
#[test]
fn the_prover_does_not_trust_narrow_numbers_too_far() {
    for source in [
        "fn f(x: i8) -> i8 ensures result > x { return x + 1; }",
        "fn f(x: u32) -> u32 ensures result < x { return x - 1; }",
        "fn f(x: u32) -> bool ensures result { return x - 1 < x; }",
        "fn f(x: int) -> bool ensures result { return x as i32 as int == x; }",
        "fn f(x: i16) -> i16 ensures result >= 0 { if x < 0 { return -x; } return x; }",
        "fn f(x: u16) -> u16 ensures result == x * 2 / 2 { return x; }",
        "fn f(x: f32) -> f32 requires x > 0.0 ensures result > x { return x + 1.0; }",
        "fn f(x: f32) -> bool ensures result { return x == x; }",
        "fn f(x: float) -> bool ensures result { return x as f32 as float == x; }",
        "fn f(x: int) -> bool ensures result { return x as f32 as int == x; }",
    ] {
        let source = format!("{source}\nfn main() {{}}\n");
        let error = verify(&source, VerifyMode::Strict).expect_err(&source);
        assert!(["E0401", "E0402"].contains(&error.code), "{source}{error}");
    }
}

#[test]
fn narrow_numbers_do_not_convert_on_their_own() {
    for (source, part) in [
        ("fn main() { let a: i32 = 5; let b: int = a; }", "i32"),
        ("fn main() { let a: i32 = 5; let b = 7; println(a + b + 1); }", "i32"),
        ("fn main() { let a: i8 = 128; }", "128"),
        ("fn main() { let a: u16 = -1; }", "-1"),
        ("fn main() { let a: f32 = 1; let b: float = a; }", "f32"),
        ("fn main() { let a: u32 = 5; println(-a); }", "signed"),
        ("fn main() { let n: i32 = 5; for i in 0..n { println(i); } }", "i32"),
        ("fn main() { let a = [1, 2]; let n: i32 = 1; println(a[n]); }", "i32"),
    ] {
        let error = verify(source, VerifyMode::Hybrid).expect_err(source);
        assert!(error.message.contains(part), "{source}: {error}");
    }
}

#[test]
fn counterexamples_with_narrow_numbers_are_replayed() {
    let need = "fn need(n: i32) requires n > 0 { println(n); }";
    for (body, is_error) in [
        ("fn f(x: i32) -> i32 ensures result != 7 { return x; }\nfn main() {}", true),
        ("fn main() { let a: i32 = 2147483647; need(a + 1); }", true),
        ("fn low(n: i32) -> i32 { return n + 1; }\nfn main() { need(low(3)); }", false),
        ("fn low(n: u8) -> i8 { return n as i8; }\nfn main() { need(low(3) as i32); }", false),
        ("fn main() { let t = (2 as i16, 3); match t { (1..5, 3) => { println(1); } _ => { println(0); } } }", false),
    ] {
        let source = format!("{need}\n{body}\n");
        let result = verify(&source, VerifyMode::Hybrid);
        assert_eq!(result.is_err(), is_error, "{source}{:?}", result.err().map(|e| e.to_string()));
    }
}
