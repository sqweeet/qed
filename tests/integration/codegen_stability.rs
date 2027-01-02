use super::*;

fn check_modes(name: &str, source: &str, expected: &str) {
    let dir = TestDir(temp_test_dir(name));
    fs::write(dir.0.join("main.qed"), source).unwrap();
    for enabled in [false, true] {
        for safe in [false, true] {
            let opts = BuildOptions {
                opt: OptConfig { enabled },
                protect: ProtectConfig { enabled: safe, seed: Some(1337) },
                ..Default::default()
            };
            let actual = compile_and_run(&dir.0, "main.qed", opts);
            assert_eq!(actual, (0, expected.into()), "opt={enabled} safe={safe}");
        }
    }
}

#[test]
fn indexed_store_reads_field_before_mutating_callback() {
    check_modes("store_index_order", r#"
struct Cursor { i: int }
fn advance(c: *Cursor) -> int { c.i = 1; return 37; }
fn reset(c: *Cursor) -> int { c.i = 0; return 42; }
fn pick(n: int) -> fn(*Cursor) -> int {
    if n == 1 { return advance; }
    return reset;
}
fn write(a: int[], c: *Cursor, f: fn(*Cursor) -> int) {
    a[c.i] = f(c);
}
fn main(argc: int, argv: *str) -> int {
    let c = new Cursor { i: 0 };
    let a = make int[2];
    write(a, c, pick(argc));
    println(a[0], a[1], c.i);
    return 0;
}
"#, "37 0 1\n");
}

#[test]
fn nested_calls_preserve_operands_and_short_circuit_order() {
    // Each evaluated call appends a digit. The first 9 must be skipped, and
    // log.digits in the arithmetic expression must be read before tick(4).
    check_modes("nested_call_order", r#"
struct Log { digits: int }
fn tick(log: *Log, n: int) -> int {
    log.digits = log.digits * 10 + n;
    return n;
}
fn other(log: *Log, n: int) -> int { return -n; }
fn pick(n: int) -> fn(*Log, int) -> int {
    if n == 1 { return tick; }
    return other;
}
fn ratio(log: *Log, n: int) -> float {
    return (tick(log, n) as float) / 2.0;
}
fn exercise(log: *Log, f: fn(*Log, int) -> int, seed: int) {
    let a = f(log, 1) + seed;
    let b = (f(log, 2) - f(log, 3)) * (log.digits + tick(log, 4));
    if (a == 2 && f(log, 5) == 5 || f(log, 9) == 0) && !(b < 0 && f(log, 6) != 6) {
        println(a, b, log.digits);
    }
    let d = (ratio(log, 7) + 0.5) * ((ratio(log, 8) + 1.0) - (ratio(log, 9) - 0.5));
    println(a, b, d as int, log.digits);
}
fn main(argc: int, argv: *str) -> int {
    let log = new Log { digits: 0 };
    exercise(log, pick(argc), argc);
    return 0;
}
"#, "2 -127 123456\n2 -127 4 123456789\n");
}

#[test]
fn large_immediates_and_scaled_offsets_do_not_overflow_codegen() {
    // The pointer helpers are compiled but never executed. Scaling their
    // indices before checking the immediate range used to wrap to -4104.
    let source = r#"
fn scale(x: int) -> int { return x * 9223372036854775807; }
fn wide(p: *int, value: int) -> int {
    p[9223372036854775295] = value;
    return p[9223372036854775295];
}
fn wide_float(p: *float, value: float) -> float {
    p[9223372036854775295] = p[9223372036854775295] + value;
    return value + p[9223372036854775295];
}
fn main(argc: int, argv: *str) -> int {
    println(scale(argc),scale(argc + 1),scale(argc + 2));
    return 0;
}
"#;
    let dir = TestDir(temp_test_dir("arm64_scaled_offsets"));
    let entry = dir.0.join("main.qed");
    fs::write(&entry, source).unwrap();
    let (arm, _) = qed::compile_to_asm_with_opt(
        &entry,
        Target::Arm64Macos,
        VerifyMode::Hybrid,
        false,
        &OptConfig { enabled: true },
        &ProtectConfig::default(),
    ).unwrap();
    assert!(!arm.contains("#-4104]"), "{arm}");
    check_modes("large_immediates", source, "9223372036854775807 -2 9223372036854775805\n");
}

#[test]
fn zero_length_arrays_and_arena_struct_stride() {
    check_modes("array_lengths", r#"
struct Pair { x: int, y: int }
fn main() {
    let p = new int[0];
    let a = make int[0];
    println(p != null, a.len);
    arena {
        let b = make Pair[3];
        b[2] = Pair { x: 21, y: 34 };
        let c = make u8[0];
        println(b[2].x, b[2].y, c.len);
    }
}
"#, "true 0\n21 34 0\n");
}

#[test]
fn unrepresentable_sizes_and_failed_internal_allocations_trap() {
    let dir = TestDir(temp_test_dir("failed_allocations"));
    let entry = dir.0.join("main.qed");
    let mock = dir.0.join("mock.c");
    let bin = bin_path(&dir.0, "alloc");
    // Only change calls in generated assembly. libc itself still uses its
    // own allocator, and no test ever requests real memory at these sizes.
    // The runtime gets the same treatment under names of its own.
    let runtime = Command::new(env!("CARGO_BIN_EXE_qedc")).arg("runtime").output().unwrap().stdout;
    let mocked = |text: &str| {
        let text = text.replace("calloc", "qed_mock_alloc").replace("qed_rt_", "qed_mock_rt_");
        text.replace("*malloc(", "*qed_mock_malloc(").replace("= malloc(", "= qed_mock_malloc(")
    };
    fs::write(&mock, format!(r#"
#include <stdlib.h>
void *qed_mock_alloc(size_t n, size_t size) {{
    return n == 1 && size == 1 ? calloc(1, 1) : NULL;
}}
void *qed_mock_malloc(size_t size) {{ return NULL; }}
{}"#, mocked(&String::from_utf8(runtime).unwrap()))).unwrap();
    fs::write(&entry, r#"
struct Pair { x: int, y: int }
extern fn calloc(n: int, size: int) -> ptr;
fn main(argc: int, argv: *str) -> int {
    if argc == 1 { let p = new int[1152921504606846976]; println(p != null); }
    if argc == 2 { let a = make Pair[576460752303423488]; println(a.len); }
    if argc == 3 { arena { let a = make u8[9223372036854775777]; println(a.len); } }
    if argc == 4 { arena { let p = new int[2305843009213693953]; println(p != null); } }
    if argc == 5 { let p = new int[1]; println(p != null); }
    if argc == 6 { let a = make int[1]; println(a.len); }
    if argc == 7 { let p = new Pair { x: 1, y: 2 }; println(p.x); }
    if argc == 8 { println(f"count={argc}"); }
    if argc == 9 { arena { let a = make int[1]; println(a.len); } }
    if argc == 10 { let a = make u8[1]; println(a.len); }
    if argc == 11 {
        let p = new u8[0];
        println(p != null, calloc(1, 8) == null);
    }
    return 0;
}
"#).unwrap();
    let target = Target::host();
    for (enabled, c) in [(false, false), (true, false), (false, true), (true, true)] {
        use qed::backend::link::{link_binary, Generated, LinkJob};
        let opt = OptConfig { enabled };
        let code = if c {
            let (text, _) = qed::compile_to_c(&entry, &BuildOptions { opt, ..Default::default() }).unwrap();
            Generated::C(mocked(&text))
        } else {
            let (text, _) = qed::compile_to_asm_with_opt(
                &entry, target, VerifyMode::Hybrid, false, &opt, &ProtectConfig::default(),
            ).unwrap();
            Generated::Assembly(mocked(&text))
        };
        link_binary(&LinkJob {
            entry: &entry,
            code: &code,
            target,
            output: &bin,
            extra_files: std::slice::from_ref(&mock),
            link_flags: &[],
            emit_asm: None,
            strip: false,
            debug: false,
            optimize: enabled,
            modules: Default::default(),
        }).unwrap();
        // The mock grants only one byte. Case 10 fails on the slice header.
        // Case 11 preserves zero-length semantics and the external C return.
        let output = Command::new(&bin).args(["x"; 10]).output().unwrap();
        assert!(output.status.success());
        assert_eq!(String::from_utf8_lossy(&output.stdout).trim_end(), "true true");
        for argc in 1..=10 {
            let output = Command::new(&bin).args(vec!["x"; argc - 1]).output().unwrap();
            let reason = if argc <= 4 { "allocation size overflow" } else { "allocation failed" };
            assert!(output.stdout.is_empty(), "argc={argc} opt={enabled} c={c}");
            assert_eq!(output.status.code(), Some(1), "argc={argc} opt={enabled} c={c}");
            assert_eq!(
                String::from_utf8_lossy(&output.stderr).trim_end(),
                format!("RUNTIME CONTRACT VIOLATION: {reason}"),
                "argc={argc} opt={enabled} c={c}"
            );
        }
    }
}
