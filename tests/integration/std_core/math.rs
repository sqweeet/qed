use super::*;

#[test]
fn test_math_integers_and_floats() {
    let src = r#"import std.math;
fn main() -> int {
    println(math.floor_div(-7, 2), math.floor_mod(-7, 2), math.floor_div(7, 2), math.floor_mod(-8, 4), math.floor_div(-8, 4));
    println(math.pow_i(3, 4), math.pow_i(2, 62), math.pow_i(-2, 63), math.pow_i(0, 0), math.pow_i(10, 18), math.pow_i(-1, 1000001));
    println(math.sqrt_i(0), math.sqrt_i(15), math.sqrt_i(16), math.sqrt_i(math.MAX_INT), math.sqrt_i(9223372030926249001), math.sqrt_i(9223372030926249000));
    println(math.gcd(12, -18), math.gcd(0, 5), math.gcd(0, 0), math.lcm(4, 6), math.lcm(0, 3), math.lcm(-4, 6));
    println(math.sign_i(-5), math.sign_i(0), math.sign_i(9), math.MIN_INT);
    let inf = 1.0 / 0.0;
    let nan = inf - inf;
    println(math.is_nan(nan), math.is_nan(1.0), math.is_inf(-inf), math.is_inf(nan), math.is_finite(math.MAX_FLOAT), math.is_finite(nan), math.is_finite(inf));
    println(math.min_f(nan, 1.0), math.min_f(1.0, nan), math.max_f(2.0, 1.0), math.clamp_f(5.0, 0.0, 1.0), math.sign_f(-0.5), math.lerp(2.0, 4.0, 0.5));
    println(math.degrees(math.PI), math.radians(180.0) == math.PI);
    return 0;
}
"#;
    assert_eq!(run_std("math_core", src), "\
-4 1 3 0 -2\n81 4611686018427387904 -9223372036854775808 1 1000000000000000000 -1\n\
0 3 4 3037000499 3037000499 3037000498\n6 5 0 12 0 12\n-1 0 1 -9223372036854775808\n\
true false true false true false false\n1 1 2 1 -1 3\n180 true\n");
    // Overflow stops the program, also for the one quotient that would trap.
    for call in ["math.pow_i(10, 19)", "math.pow_i(-2, 64)", "math.lcm(math.MAX_INT, 2)"] {
        let dir = TestDir(temp_test_dir("math_overflow"));
        fs::write(dir.0.join("main.qed"), format!("import std.math;\nfn main() -> int {{ println({call}); return 0; }}\n")).unwrap();
        let bin = build_std(&dir.0, "over", VerifyMode::Strict, true);
        let output = feed(&mut Command::new(bin), "");
        assert!(!output.status.success(), "{call}");
        assert!(String::from_utf8_lossy(&output.stderr).contains("integer overflow"), "{call}: {output:?}");
    }
}

/// Linux keeps the functions of math in a library of their own. Nobody has to
/// name it, for C files and for `extern fn` of the program as well.
#[test]
fn the_math_library_needs_no_flag() {
    let dir = TestDir(temp_test_dir("math_library"));
    // The values come at run time, so the C compiler cannot work them out.
    fs::write(dir.0.join("main.qed"), r#"import std.math;
import std.os;
extern fn tgamma(x: float) -> float;
extern fn root(x: float) -> float;
fn main() {
    let one = os.args().len as float + 1.0;
    println((math.sin(one) * 1000.0) as int, (math.pow(one + 1.0, 10.5) * 10.0) as int, math.fmod(one * 7.5, 2.0));
    println(math.round(tgamma(one * 5.0)), math.round(root(one * 27.0)));
}
"#).unwrap();
    fs::write(dir.0.join("root.c"), "#include <math.h>\ndouble root(double x) { return cbrt(x); }\n").unwrap();
    let mut all = crate::backend_audit::modes();
    all.push(("quick", BuildOptions { quick: true, ..Default::default() }));
    for (mode, opts) in all {
        let opts = BuildOptions { extra_c_files: vec![dir.0.join("root.c")], ..opts };
        assert!(opts.link_flags.is_empty());
        assert_eq!(compile_and_run(&dir.0, "main.qed", opts), (0, "841 14481 1.5\n24 3\n".into()), "{mode}");
    }
    // Without a C file one call of the compiler does everything.
    fs::write(dir.0.join("alone.qed"), "import std.math;\nimport std.os;\nfn main() { println((math.exp(os.args().len as float + 1.0) * 1000.0) as int); }\n").unwrap();
    for (mode, opts) in crate::backend_audit::modes() {
        assert_eq!(compile_and_run(&dir.0, "alone.qed", opts), (0, "2718\n".into()), "{mode}");
    }
}
