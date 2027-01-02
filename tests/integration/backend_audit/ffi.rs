//! Calls between QED and C.
use super::*;

/// Compiles and runs one program with its C file in every code generation mode.
fn check_ffi(name: &str, source: &str, c: &str, expected: &str) {
    let dir = TestDir(temp_test_dir(name));
    fs::write(dir.0.join("main.qed"), source).unwrap();
    fs::write(dir.0.join("native.c"), c).unwrap();
    for (mode, mut opts) in modes() {
        opts.extra_c_files = vec![dir.0.join("native.c")];
        let actual = compile_and_run(&dir.0, "main.qed", opts);
        assert_eq!(actual, (0, expected.into()), "{mode}");
    }
}

#[test]
fn narrow_c_results_ignore_the_upper_register_bits() {
    // The C ABIs leave the bits above a bool or a byte undefined. Returning a
    // wider integer puts known garbage there.
    check_ffi("ffi_narrow", r#"
extern fn c_false() -> bool; extern fn c_true() -> bool; extern fn c_byte(n: i32) -> u8;
extern fn c_neg(x: i32) -> i32;
fn main() {
    if c_false() { println("BUG"); } else { println("false"); }
    let t = c_true();
    println(t, t == true, !t, c_false() == false);
    println(c_byte(7), c_byte(7) as int + 1, c_neg(5), c_neg(-5));
}
"#, "int c_false(void) { return 0x100; }\nint c_true(void) { return 0x7f01; }\n\
     int c_byte(int n) { return 0x7fff00 | n; }\nint c_neg(int x) { return -x; }\n",
    "false\ntrue true false true\n7 8 -5 5\n");
}

#[test]
fn variadic_functions_get_every_argument() {
    check_ffi("ffi_variadic", r#"
extern fn snprintf(buf: ptr, n: int, fmt: str, ...) -> i32;
extern fn sscanf(text: str, fmt: str, ...) -> i32;
extern fn add_all(count: i32, ...) -> float;
enum Color { Red, Green }
fn next(n: *int) -> int { n[0] += 1; return n[0]; }
fn main() {
    let b = make u8[256];
    let n = make int[1];
    let x = 2.25;
    println(snprintf(b.ptr as ptr, b.len, "plain"), b.ptr as str);
    let used = snprintf(b.ptr as ptr, b.len, "%lld %g %s %d %c %d|%g|%lld %lld %lld|%g %g %g %g %g %g %g %g %g|%d %lld",
        7, 1.5, f"hi{x}", -3, 65, true, x, next(n.ptr), next(n.ptr), next(n.ptr),
        1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.5, Color.Green, null);
    println(used > 50, b.ptr as str);
    let v = make int[1]; let w = make float[1];
    println(sscanf("12 5.5", "%lld %lf", v.ptr, w.ptr), v[0], w[0]);
    println(add_all(3, 1.5, 2.5, 3.5));
}
"#, "#include <stdarg.h>\ndouble add_all(int n, ...) { va_list ap; double s = 0; va_start(ap, n);\n\
     while (n--) s += va_arg(ap, double); va_end(ap); return s; }\n",
    "5 plain\ntrue 7 1.5 hi2.25 -3 A 1|2.25|1 2 3|1 2 3 4 5 6 7 8 9.5|1 0\n2 12 5.5\n7.5\n");
}

#[test]
fn c_can_call_qed_functions() {
    // The C side passes garbage above its narrow arguments, as the ABIs allow.
    check_ffi("ffi_callbacks", r#"
extern fn qsort(base: ptr, n: int, size: int, cmp: fn(ptr, ptr) -> i32);
extern fn narrow(f: fn(i32, u8, bool, float, int) -> i32) -> i32;
extern fn maybe(f: fn() -> void) -> bool;
extern fn negate(x: i32) -> i32;
fn down(a: ptr, b: ptr) -> int {
    let x = a as *int; let y = b as *int;
    if x[0] > y[0] { return -1; }
    if x[0] < y[0] { return 1; }
    return 0;
}
fn show(a: int, b: u8, c: bool, d: float, e: int) -> int { println(a, b, c, d, e); return a - 1; }
fn hello() { println("called"); }
fn apply(f: fn(int) -> int, x: int) -> int { return f(x); }
fn main() {
    let a = [3, 9, 1, 7];
    qsort(a.ptr as ptr, a.len, 8, down);
    println(a[0], a[1], a[2], a[3]);
    println(narrow(show));
    println(maybe(hello), maybe(null));
    println(apply(negate, 5));
}
"#, "#include <stdlib.h>\n#include <stdbool.h>\n\
     typedef long long wide;\n\
     int narrow(int (*f)(wide, wide, wide, double, wide)) { return f(0x77fffffffeLL, 0x7705, 0x7700, 1.5, 1LL << 40); }\n\
     bool maybe(void (*f)(void)) { if (!f) return false; f(); return true; }\n\
     int negate(int x) { return -x; }\n",
    "9 7 3 1\n-2 5 false 1.5 1099511627776\n-3\ncalled\ntrue false\n-5\n");
}

/// The type behind `...` is the one of the function. A C function goes back to
/// C as it is, not in the shape that QED calls.
#[test]
fn functions_behind_dots_get_what_c_passes() {
    check_ffi("ffi_dots", r#"
enum Col { Red = -1, Blue = 2 }
extern fn qed(n: i32, ...) -> int;
extern fn raw(n: i32, ...) -> int;
extern fn sum(a: i32, b: u8, c: Col) -> i32;
fn show(a: i32, b: u8, c: Col, d: bool) -> int { println(a, b, c, d); return a as int; }
fn main() { println(qed(0, show), raw(0, sum)); }
"#, "#include <stdarg.h>\ntypedef long long wide;\n\
     wide qed(int n, ...) { va_list l; va_start(l, n); void *f = va_arg(l, void *); va_end(l);\n\
     return ((wide (*)(wide, wide, wide, wide))f)(0x77fffffffeLL, 0x7705, 0x77ffffffffLL, 0x7700); }\n\
     int sum(int a, unsigned char b, int c) { return a + b + c; }\n\
     wide raw(int n, ...) { va_list l; va_start(l, n); void *f = va_arg(l, void *); va_end(l);\n\
     return f == (void *)sum ? ((int (*)(int, unsigned char, int))f)(-7, 200, -1) : -1; }\n",
    "-2 5 Red false\n-2 192\n");
}

/// A `match` without `_` on a value from C is checked.
#[test]
fn c_may_return_a_number_that_is_no_variant() {
    let dir = TestDir(temp_test_dir("ffi_no_variant"));
    let source = "enum Col { Red = -1, Blue = 2 } extern fn wrong() -> Col;
fn main() { println(match wrong() { Col.Red => 1, Col.Blue => 2 }); }";
    fs::write(dir.0.join("main.qed"), source).unwrap();
    fs::write(dir.0.join("wrong.c"), "int wrong(void) { return 7; }").unwrap();
    for (mode, mut opts) in modes() {
        opts.extra_c_files = vec![dir.0.join("wrong.c")];
        let (code, _, output) = compile_and_watch(&dir.0, "main.qed", opts);
        assert!(code != 0 && output.contains("match on 'Col' got a value"), "{mode}: {code} {output}");
    }
    let err = qed::verify_file(&dir.0.join("main.qed"), VerifyMode::Strict, false).unwrap_err().to_string();
    assert!(err.contains("E0319"), "{err}");
}

/// Assemblers take these names for registers and operators.
#[test]
fn c_functions_may_be_named_like_registers() {
    check_ffi("ffi_names", r#"
extern fn far(x: int) -> int; extern fn near(x: int) -> int; extern fn offset(x: int) -> int;
extern fn rax(x: int) -> int; extern fn eq(x: int) -> int; extern fn sp(x: int) -> int;
fn apply(f: fn(int) -> int, x: int) -> int { return f(x); }
fn main() {
    println(far(1), near(1), offset(1), rax(1), eq(1), sp(1));
    println(apply(far, 2), apply(near, 2), apply(offset, 2), apply(rax, 2), apply(eq, 2), apply(sp, 2));
}
"#, "#define F(name, k) long long name(long long x) { return x * 10 + k; }\n\
     F(far, 1) F(near, 2) F(offset, 3) F(rax, 4) F(eq, 5) F(sp, 6)\n",
    "11 12 13 14 15 16\n21 22 23 24 25 26\n");
}

/// Each module gets the result width that it declared, in every build: the
/// choice once followed the random order of a hash map.
#[test]
fn modules_may_declare_a_c_function_differently() {
    let dir = TestDir(temp_test_dir("ffi_two_declarations"));
    let module = |ty: &str| format!("\
extern fn far(x: {ty}) -> {ty};
fn apply(f: fn(int) -> int) -> int {{ return f(-1); }}
fn direct() -> int {{ return far(-1); }}
fn indirect() -> int {{ return apply(far); }}");
    fs::write(dir.0.join("short.qed"), module("i32")).unwrap();
    fs::write(dir.0.join("long.qed"), module("int")).unwrap();
    fs::write(dir.0.join("main.qed"), "import short; import long;
fn main() { println(short.direct(), short.indirect(), long.direct(), long.indirect()); }").unwrap();
    fs::write(dir.0.join("far.c"), "long long far(long long x) { return (int)x + 5000000000LL; }").unwrap();
    for (mode, opts) in modes() {
        for _ in 0..3 {
            let opts = BuildOptions { extra_c_files: vec![dir.0.join("far.c")], ..opts.clone() };
            let actual = compile_and_run(&dir.0, "main.qed", opts);
            assert_eq!(actual, (0, "705032703 705032703 4999999999 4999999999\n".into()), "{mode}");
        }
    }
}

#[test]
fn foreign_declarations_that_cannot_work_are_rejected() {
    let cases = [
        ("extern fn printf(fmt: str, x: int) -> i32; fn main() { printf(\"%lld\", 1); }", "E0323"),
        ("extern \"open\" fn c_open(path: str, flags: i32, mode: i32) -> i32; fn main() {}", "E0323"),
        ("extern fn snprintf(b: ptr, n: int, ...) -> i32; fn main() {}", "E0323"),
        ("extern fn f(...) -> i32; fn main() {}", "E0205"),
        ("fn f(a: int, ...) {} fn main() {}", "E0205"),
        ("extern fn f(a: int, ...); fn main() { f(1, [1, 2]); }", "E0301"),
        ("extern fn f(a: int, ...); fn main() { f(); }", "E0318"),
        ("extern fn f(a: int, ...); fn main() { let g = f; }", "E0301"),
        ("extern fn each(f: fn(bool) -> void); fn show(b: bool) {} fn main() { let g = show; each(g); }", "E0301"),
        ("extern fn each(f: fn(int[]) -> void); fn main() {}", "E0301"),
        ("enum E { A = 1 } extern fn each(f: fn(E) -> void); fn show(e: E) {} fn main() { let g = show; each(g); }", "E0301"),
        ("extern fn each(n: int, ...); fn show(b: i32) {} fn main() { let g = show; each(1, g); }", "E0301"),
        ("enum E { A = 2147483648 } extern fn f(e: E); fn main() {}", "E0301"),
        ("enum E { A = -2147483649 } extern fn f() -> E; fn main() {}", "E0301"),
        ("enum E { A = 2147483648 } extern fn each(f: fn(int) -> E); fn main() {}", "E0301"),
        ("extern fn get() -> fn(int) -> int; fn main() {}", "E0301"),
    ];
    for (source, code) in cases {
        let dir = TestDir(temp_test_dir("ffi_rejects"));
        fs::write(dir.0.join("main.qed"), source).unwrap();
        let err = qed::verify_file(&dir.0.join("main.qed"), VerifyMode::Hybrid, false).unwrap_err().to_string();
        assert!(err.contains(code), "{source}\n{err}");
    }
    // Without extra arguments a fixed declaration is correct.
    check_all("ffi_open", "extern fn printf(fmt: str) -> i32; fn main() { printf(\"ok\\n\"); }", "ok\n");
}
