//! C may assume that slice elements are only reached as their own type. These
//! programs reach memory in every other way QED allows.
use qed::backend::Codegen;

use super::backend_audit::check_all;
use super::narrow::{check_c, lines};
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

/// Slices inside tuples, seen through raw pointers and through another tuple.
#[test]
fn slices_in_tuples_are_seen_through_casts() {
    check("alias_tuples", r#"
struct Raw { a: float[], n: int }
fn mk(n: int) -> (int[], str) { let a = make int[n]; for i in 0..n { a[i] = i; } return (a, f"n{n}"); }
fn main() {
    let ts = make (int, float)[6]; let raw = ts.ptr as *int; let t = 0;
    for i in 0..6 { ts[i] = (i, 1.0); raw[i * 2 + 1] = 4611686018427387904; raw[i * 2] += 1; let (a, b) = ts[i]; t += a + b as int; }
    let (xs, name) = mk(9); xs[3] = 40; let bits = xs.ptr as *float; bits[0] = 2.0; t += xs[0] >> 60; t += xs[3] + name.len;
    let v: *Vec<(str, int[])> = new_vec(); for i in 0..5 { let r = make int[i + 1]; r[i] = i; v.push((f"r{i}", r)); }
    for (s, r) in v { r[0] += s.len; t = t * 3 + r[0] + r[r.len - 1]; }
    println(t);
}
"#, "19659\n", true);
    check("alias_tuple_view", r#"
struct A { t: (int[], int) } struct B { t: (float[], int) }
fn cast<T>(p: ptr) -> *T { return p as *T; }
fn main() { let xs = make int[4]; let a = new A { t: (xs, 0) }; let b = cast<B>(a); let s = 0; for i in 0..4 { a.t.0[i] = 0; b.t.0[i] = 2.0; s += a.t.0[i] >> 60; } println(s); }
"#, "16\n", false);
}

/// Every narrow type, `f32` and the elements of `extern struct` slices, each
/// next to a raw view of the same memory. C functions return pointers into it.
#[test]
fn narrow_slices_share_memory_with_raw_views_and_c() {
    check_c("alias_narrow", include_str!("aliasing/narrow.qed"), include_str!("aliasing/narrow.c"),
        &lines(include_str!("aliasing/narrow.txt")));
}

/// Bytes between fields are zero, also in blocks that held something else.
#[test]
fn padding_never_shows_old_bytes() {
    check_c("alias_padding", include_str!("aliasing/padding.qed"), include_str!("aliasing/padding.c"),
        &lines(include_str!("aliasing/padding.txt")));
}

/// Module variables that own slices, and raw pointers to them.
#[test]
fn slices_of_module_variables_share_memory_with_raw_views() {
    check_all("alias_variables", include_str!("aliasing/variables.qed"), &lines(include_str!("aliasing/variables.txt")));
}

/// `std/map` reads eight bytes of a text at once, wherever they start.
#[test]
fn numbers_at_odd_addresses() {
    check_all("alias_unaligned", include_str!("aliasing/unaligned.qed"), &lines(include_str!("aliasing/unaligned.txt")));
}

/// C returns a pointer into an object it was given, as a type with other slices.
#[test]
fn a_typed_pointer_from_c_may_lead_into_its_argument() {
    check_c("alias_from_c", r#"
struct A { own s: int[]; n: int; }
struct B { own s: float[]; n: int; }
extern fn view(p: *A) -> *B;
fn spin(a: *A, b: *B) -> int {
    let sum = 0;
    for i in 0..a.s.len { a.s[i] = 0; b.s[i] = 1.0; sum += a.s[i] >> 52; }
    return sum;
}
fn main() { let a = new A { s: make int[4], n: 1 }; println(spin(a, view(a))); }
"#, "void *view(void *p) { return p; }\n", "4092\n");
}

/// Array literals as arguments of functions that read, write, keep, return or
/// free them. Every call gets the elements as they are written in the program.
#[test]
fn array_literals_as_arguments_are_always_fresh() {
    let (source, expected) = (include_str!("aliasing/literals.qed"), lines(include_str!("aliasing/literals.txt")));
    check_all("alias_literals", source, &expected);
}

/// A literal that is only read allocates nothing. All others do.
#[test]
fn only_literals_that_nobody_changes_are_static() {
    let dir = TestDir(temp_test_dir("alias_static_literal"));
    let entry = dir.0.join("main.qed");
    let text = |body: &str| {
        fs::write(&entry, format!("extern fn fill(p: ptr);\n{body}\nfn main() {{ println(f([5, 6, 7])); }}\n")).unwrap();
        qed::compile_to_c(&entry, &BuildOptions::default()).unwrap().0
    };
    let fixed = |body: &str| text(body).contains("_qed_literal_0_data[]");
    assert!(fixed("fn f(a: int[]) -> int { let n = 0; for x in a { n += x; } return n; }"));
    for body in [
        "fn f(a: int[]) -> int { a[1] = 2; return a[1]; }",
        "fn f(a: int[]) -> int { let b = a; let set = fn() { b[1] = 2; }; set(); return a[1]; }",
        "fn f(a: int[]) -> int { fill(a.ptr as ptr); return a[1]; }",
        "fn g(a: int[]) { let p = a.ptr; p[0] = 1; }\nfn f(a: int[]) -> int { g(a); return a[0]; }",
        "fn f(a: int[]) -> int[] { return a; }",
        "fn f(own a: int[]) -> int { return a[0]; }",
    ] {
        assert!(!fixed(body), "{body}");
    }
}

/// The write happens in another function than the one that captures the slice.
#[test]
fn a_closure_cannot_write_to_a_constant() {
    let dir = TestDir(temp_test_dir("alias_closure_constant"));
    let entry = dir.0.join("main.qed");
    for (body, ok) in [
        ("fn main() { let w = W; let add = fn(n: int) { w[0] += n; }; add(3); }", false),
        ("fn run(f: closure(int) -> void) { f(3); }\nfn g(w: int[]) { run(fn(n: int) { w[0] += n; }); }\nfn main() { g(W); }", false),
        ("fn g(w: int[]) { let f = fn() { let h = fn(k: int) { w[0] += k; }; h(1); }; f(); }\nfn main() { g(W); }", false),
        ("fn main() { let w = W; let out = [0, 0]; let f = fn(n: int) { out[0] += w[n]; }; f(1); println(out); }", true),
    ] {
        fs::write(&entry, format!("const W = [1, 2, 3];\n{body}\n")).unwrap();
        let result = qed::compile_to_c(&entry, &BuildOptions::default()).map(|_| ()).map_err(|e| e.code.to_string());
        assert_eq!(result, if ok { Ok(()) } else { Err("E0320".into()) }, "{body}");
    }
}
