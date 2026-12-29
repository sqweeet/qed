//! C may assume that slice elements are only reached as their own type. These
//! programs reach memory in every other way QED allows.
use qed::backend::Codegen;

use super::*;

fn check(name: &str, source: &str, expected: &str, typed: bool) {
    let dir = TestDir(temp_test_dir(name));
    let entry = dir.0.join("main.qed");
    fs::write(&entry, source).unwrap();
    for enabled in [false, true] {
        for codegen in [Codegen::C, Codegen::Asm] {
            let opts = BuildOptions { opt: OptConfig { enabled }, codegen, ..Default::default() };
            assert_eq!(compile_and_run(&dir.0, "main.qed", opts), (0, expected.into()), "opt={enabled} {codegen:?}");
        }
    }
    let text = qed::compile_to_c(&entry, &BuildOptions::default()).unwrap().0;
    assert_eq!(text.contains("typedef double edouble"), typed, "{name}");
}

#[test]
fn rows_and_raw_views_of_a_slice_see_each_other() {
    check("alias_views", r#"
fn both(xs: float[], raw: *int, n: int) -> int {
    let sum = 0;
    for i in 0..n {
        raw[i] = 0;
        xs[i] = 1.0;
        sum += raw[i] >> 52;
    }
    return sum;
}
fn header(rows: float[][], i: int) -> float {
    let total = 0.0;
    for j in 0..rows[i].len {
        rows[i][j] = j as float;
        total += rows[i][j] + rows[i].len as float;
    }
    return total;
}
struct Cell { a: int, b: float }
fn cells(cs: Cell[], raw: *float) -> int {
    let sum = 0;
    for i in 0..cs.len {
        cs[i].a = 0;
        raw[2 * i] = 1.0;
        sum += cs[i].a >> 52;
    }
    return sum;
}
fn main() {
    let xs = make float[64];
    println(both(xs, xs.ptr as *int, 64));
    let rows = make float[3][100];
    println(header(rows, 1));
    let cs = make Cell[8];
    println(cells(cs, cs.ptr as *float));
}
"#, "65472\n14950\n8184\n", true);
}

/// A cast can give one buffer two element types.
#[test]
fn a_cast_that_changes_a_slice_field_turns_the_assumption_off() {
    let source = |view: &str, cast: &str| format!(r#"
struct Ints {{ s: int[], n: int }}
{view}
fn spin(a: *Ints, b: *View) -> int {{
    let sum = 0;
    for i in 0..a.s.len {{
        a.s[i] = 0;
        b.s[i] = 1.0;
        sum += a.s[i] >> 52;
    }}
    return sum;
}}
fn pass(p: ptr) -> ptr {{ return p; }}
fn main() {{
    let a = new Ints {{ s: make int[4], n: 1 }};
    println(spin(a, {cast}));
}}
"#);
    let floats = "struct View { s: float[] }";
    check("alias_direct", &source(floats, "a as *View"), "4092\n", false);
    check("alias_silent", &source(floats, "pass(a) as *View"), "4092\n", false);
}

#[test]
fn constant_numbers_keep_their_bits() {
    check("alias_constants", r#"
const F: float[] = [1.0, -0.0, 1e999, -1e999, 0.1, 5e-324, 1.7976931348623157e308, 3.0];
const N: int[] = [-9223372036854775807 - 1, 9223372036854775807, -1];
const B: bool[] = [true, false];
fn main() {
    for x in F { print(x, ""); }
    for n in N { print(n, ""); }
    println(B[0], B[1]);
}
"#, "1 -0 inf -inf 0.1 5e-324 1.7976931348623157e+308 3 -9223372036854775808 9223372036854775807 -1 true false\n", true);
}
