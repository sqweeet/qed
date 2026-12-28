//! Calls between QED and C.
use super::*;

/// Compiles and runs one program with its C file in every code generation mode.
fn check_ffi(name: &str, source: &str, c: &str, expected: &str) {
    let dir = TestDir(temp_test_dir(name));
    fs::write(dir.0.join("main.qed"), source).unwrap();
    fs::write(dir.0.join("native.c"), c).unwrap();
    for (mode, mut opts) in modes() {
        opts.link_flags = vec![dir.0.join("native.c").to_string_lossy().into()];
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
