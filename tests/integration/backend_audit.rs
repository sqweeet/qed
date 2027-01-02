use super::*;
use qed::backend::Codegen;

#[path = "backend_audit/cache.rs"]
mod cache;
#[path = "backend_audit/driver.rs"]
mod driver;
#[path = "backend_audit/ffi.rs"]
mod ffi;
#[path = "backend_audit/literals.rs"]
mod literals;
#[path = "backend_audit/native.rs"]
mod native;
#[path = "backend_audit/order.rs"]
mod order;
#[path = "backend_audit/print.rs"]
mod print;
#[path = "backend_audit/semantics.rs"]
mod semantics;

/// Compiles and runs one program in every code generation mode.
pub(crate) fn check_all(name: &str, source: &str, expected: &str) {
    let dir = TestDir(temp_test_dir(name));
    fs::write(dir.0.join("main.qed"), source).unwrap();
    for (mode, opts) in modes() {
        let actual = compile_and_run(&dir.0, "main.qed", opts);
        assert_eq!(actual, (0, expected.into()), "{mode}");
    }
}

pub(crate) fn modes() -> Vec<(&'static str, BuildOptions)> {
    // Linux keeps the functions of `std/math` in a library of their own.
    let base = || BuildOptions { link_flags: vec!["-lm".into()], ..BuildOptions::default() };
    let no_opt = || OptConfig { enabled: false };
    vec![
        ("c", BuildOptions { codegen: Codegen::C, ..base() }),
        ("c no-opt", BuildOptions { codegen: Codegen::C, opt: no_opt(), ..base() }),
        ("asm", BuildOptions { codegen: Codegen::Asm, ..base() }),
        ("asm no-opt", BuildOptions { codegen: Codegen::Asm, opt: no_opt(), ..base() }),
        ("safe", BuildOptions { protect: ProtectConfig { enabled: true, seed: Some(7) }, ..base() }),
    ]
}

#[test]
fn compound_assignment_evaluates_its_target_once() {
    check_all("compound_once", r#"
struct Box { v: int; data: int[]; }
struct Ctx { calls: int; box: *Box; }
fn next(c: *Ctx) -> int { c.calls += 1; return c.calls; }
fn get(c: *Ctx) -> *Box { c.calls += 1; return c.box; }
fn main() {
    let c = new Ctx { calls: 0, box: new Box { v: 10, data: [0, 10, 20, 30, 40] } };
    get(c).v += 1;
    println(c.box.v, c.calls);
    c.calls = 0;
    let a = [0, 10, 20, 30, 40];
    a[next(c)] += 5;
    println(a[1], a[2], c.calls);
    c.calls = 0;
    get(c).data[next(c)] += next(c);
    println(c.box.data[1], c.calls);
    c.calls = 3;
    get(c).data[c.calls] -= next(c);
    println(c.box.data[3], c.calls);
    a[next(c) - 6] <<= 2;
    println(a[0], c.calls);
}
"#, "11 1\n15 20 1\n12 3\n26 5\n0 6\n");
}

#[test]
fn stores_evaluate_the_value_before_reading_the_buffer() {
    check_all("store_order", r#"
struct Buf { data: int[]; at: int; }
fn grow(b: *Buf) -> int { b.data = make int[8]; b.at = 6; return 77; }
fn shrink(b: *Buf) -> int { b.data = make int[2]; return 5; }
fn main() {
    let b = new Buf { data: make int[2], at: 1 };
    b.data[b.at] = grow(b);
    println(b.data.len, b.data[1], b.data[6]);
    b.data[1] += grow(b) * 0;
    println(b.data[1]);
    b.data[1] = shrink(b);
    println(b.data.len, b.data[1]);
}
"#, "8 77 0\n77\n2 5\n");

    // The bounds check sees the buffer the value left behind. Its length is
    // unknown at compile time, or the prover would refuse the program.
    let dir = TestDir(temp_test_dir("store_order_bounds"));
    fs::write(dir.0.join("main.qed"), r#"
struct Buf { data: int[]; }
fn shrink(b: *Buf, n: int) -> int { b.data = make int[n]; return 5; }
fn main(argc: int, argv: *str) {
    let b = new Buf { data: make int[8] };
    b.data[6] = shrink(b, argc + 1);
    println("unreachable");
}
"#).unwrap();
    for (mode, opts) in modes() {
        let (code, out) = compile_and_run(&dir.0, "main.qed", opts);
        assert_ne!(code, 0, "{mode}: {out}");
        assert!(!out.contains("unreachable"), "{mode}: {out}");
    }
}
