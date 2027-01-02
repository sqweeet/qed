use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use qed::backend::Target;
use qed::opt::OptConfig;
use qed::protect::ProtectConfig;
use qed::prover::VerifyMode;
use qed::BuildOptions;

static TEST_COUNTER: AtomicUsize = AtomicUsize::new(0);

fn temp_test_dir(name: &str) -> PathBuf {
    let id = TEST_COUNTER.fetch_add(1, Ordering::SeqCst);
    let dir = std::env::temp_dir().join(format!(
        "qed_test_{}_{}_{}",
        name,
        std::process::id(),
        id
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

/// Escape text inserted inside a quoted QED string, including Windows path separators.
fn escape_qed_string(text: &str) -> String {
    text.replace('\\', "\\\\").replace('"', "\\\"")
}

/// Compiled-binary path with the correct extension for the host OS (.exe on Windows).
fn bin_path(dir: &Path, name: &str) -> PathBuf {
    if cfg!(target_os = "windows") {
        dir.join(format!("{}.exe", name))
    } else {
        dir.join(name)
    }
}

fn compile_and_run(dir: &Path, entry: &str, opts: BuildOptions) -> (i32, String) {
    let (code, stdout, _) = compile_and_watch(dir, entry, opts);
    (code, stdout)
}

/// Exit code, stdout and stderr. The message of a failed check is on stderr.
fn compile_and_watch(dir: &Path, entry: &str, opts: BuildOptions) -> (i32, String, String) {
    let bin = bin_path(dir, "app_bin");
    qed::compile_to_binary(&dir.join(entry), &bin, &opts)
        .unwrap_or_else(|e| panic!("compilation failed:\n{}", e));
    let output = Command::new(&bin).output().expect("failed to run compiled binary");
    // The text mode of the Windows CRT writes CRLF for LF.
    let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).replace("\r\n", "\n");
    (output.status.code().unwrap_or(-1), text(&output.stdout), text(&output.stderr))
}

#[test]
fn test_formal_proofs_strict_verified_example() {
    let entry = Path::new("examples/verified/main.qed");
    let report = qed::verify_file(entry, VerifyMode::Strict, true)
        .unwrap_or_else(|e| panic!("strict verification failed:\n{}", e));

    assert!(report.proven_count() >= 10, "expected >=10 proven obligations, got {}", report.proven_count());
    assert_eq!(report.runtime_count(), 0);
    assert_eq!(report.disproven_count(), 0);
}

#[test]
fn test_disproven_postcondition_produces_real_counterexample() {
    let dir = temp_test_dir("bad_clamp");
    fs::write(
        dir.join("main.qed"),
        r#"
fn buggy_clamp(x: int, lo: int, hi: int) -> int
    requires lo <= hi
    ensures result >= lo && result <= hi
{
    if x < lo {
        return lo;
    }
    // BUG: forgot `if x > hi { return hi; }`!
    return x;
}

fn main() -> int {
    return buggy_clamp(5, 0, 10);
}
"#,
    )
    .unwrap();

    let err = qed::verify_file(&dir.join("main.qed"), VerifyMode::Hybrid, true)
        .expect_err("buggy_clamp should be disproven!");
    assert_eq!(err.code, "E0401");
    let ce = err
        .counterexample
        .as_ref()
        .expect("expected concrete counterexample");

    // Verify the counterexample actually violates the postcondition!
    let get = |k: &str| ce.iter().find(|(n, _)| n == k).map(|(_, v)| *v).unwrap_or(0);
    let x = get("x");
    let lo = get("lo");
    let hi = get("hi");
    assert!(lo <= hi, "counterexample must satisfy requires (lo <= hi): {:?}", ce);
    assert!(x >= lo && x > hi, "counterexample must break ensures (x > hi): {:?}", ce);

    // Also ensure JSON format includes counterexample
    let json = err.to_json();
    assert!(json.contains("\"code\":\"E0401\""), "json: {}", json);
    assert!(json.contains("\"counterexample\":{"), "json: {}", json);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_disproven_call_precondition() {
    let dir = temp_test_dir("bad_call");
    fs::write(
        dir.join("main.qed"),
        r#"
fn clamp(x: int, lo: int, hi: int) -> int
    requires lo <= hi
    ensures result >= lo && result <= hi
{
    if x < lo { return lo; }
    if x > hi { return hi; }
    return x;
}

fn main() -> int {
    return clamp(50, 10, 0);
}
"#,
    )
    .unwrap();

    let err = qed::verify_file(&dir.join("main.qed"), VerifyMode::Hybrid, true)
        .expect_err("calling clamp with lo=10 > hi=0 must fail!");
    assert_eq!(err.code, "E0402");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_division_by_zero_strict_vs_hybrid() {
    let dir = temp_test_dir("div_zero");
    fs::write(
        dir.join("main.qed"),
        r#"
fn unsafe_div(a: int, b: int) -> int {
    return a / b;
}

fn main() -> int {
    println(unsafe_div(10, 2));
    return 0;
}
"#,
    )
    .unwrap();

    // Strict mode rejects unguarded division with counterexample b = 0
    let err = qed::verify_file(&dir.join("main.qed"), VerifyMode::Strict, true)
        .expect_err("strict mode must reject unguarded division");
    assert_eq!(err.code, "E0404");

    // Hybrid mode compiles with a runtime check and succeeds when b != 0
    let (code, out) = compile_and_run(&dir, "main.qed", BuildOptions::default());
    assert_eq!(code, 0);
    assert_eq!(out, "5\n");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_loop_invariant_proves_post_loop_equality() {
    let dir = temp_test_dir("loop_inv");
    fs::write(
        dir.join("main.qed"),
        r#"
fn walk(n: int) -> int
    requires n >= 0
    ensures result == n
{
    let i = 0;
    while i < n
        invariant i >= 0 && i <= n
    {
        i += 1;
    }
    prove(i == n);
    return i;
}

fn main() -> int {
    let r = walk(42);
    prove(r == 42);
    println(r);
    return 0;
}
"#,
    )
    .unwrap();

    let (code, out) = compile_and_run(
        &dir,
        "main.qed",
        BuildOptions {
            verify_mode: Some(VerifyMode::Strict),
            ..Default::default()
        },
    );
    assert_eq!(code, 0);
    assert_eq!(out, "42\n");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_c_ffi_example_with_struct_and_floats() {
    let dir = temp_test_dir("c_ffi_run");
    let bin = bin_path(&dir, "c_ffi_bin");
    let opts = BuildOptions {
        verify_mode: Some(VerifyMode::Strict),
        extra_c_files: vec![PathBuf::from("examples/c_ffi/native.c")],
        link_flags: vec!["-lm".to_string()],
        ..Default::default()
    };
    qed::compile_to_binary(Path::new("examples/c_ffi/main.qed"), &bin, &opts)
        .unwrap_or_else(|e| panic!("C FFI compile failed:\n{}", e));

    let out = Command::new(&bin).output().unwrap();
    assert!(out.status.success(), "C FFI binary failed: {:?}", out);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("Vec2(3, 4) length from C = 5"));
    assert!(stdout.contains("dot product from C = 14"));
    assert!(stdout.contains("c_sign_i32(-77) = -1"));
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_xor_neural_network_trains_natively_on_arm64() {
    let dir = temp_test_dir("xor_nn");
    let bin = bin_path(&dir, "xor_bin");
    let opts = BuildOptions {
        verify_mode: Some(VerifyMode::Hybrid),
        link_flags: vec!["-lm".to_string()],
        ..Default::default()
    };
    qed::compile_to_binary(Path::new("examples/neural_net/xor_net.qed"), &bin, &opts)
        .unwrap_or_else(|e| panic!("XOR NN compile failed:\n{}", e));

    let out = Command::new(&bin).output().unwrap();
    assert!(
        out.status.success(),
        "XOR NN assertions failed:\n{}",
        String::from_utf8_lossy(&out.stdout)
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_builtin_test_runner() {
    let dir = temp_test_dir("runner");
    let bin = bin_path(&dir, "test_bin");
    let opts = BuildOptions {
        verify_mode: Some(VerifyMode::Strict),
        test_mode: true,
        ..Default::default()
    };
    qed::compile_to_binary(Path::new("examples/verified/main.qed"), &bin, &opts)
        .unwrap_or_else(|e| panic!("test runner compile failed:\n{}", e));

    let out = Command::new(&bin).output().unwrap();
    assert!(out.status.success());
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("[PASS] verified math contracts"), "stdout: {}", stdout);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_protect_flattening_mba_constants_and_opaque_predicates() {
    let dir = temp_test_dir("protect_asm");
    fs::write(
        dir.join("main.qed"),
        r#"
fn secret_check(x: int) -> int {
    let acc = 0;
    for (let i = 0; i < 6; i += 1) {
        if i == 2 {
            continue;
        }
        if i == 5 {
            break;
        }
        acc += x + 31337;
    }
    return acc;
}

fn main() -> int {
    println(secret_check(10));
    return 0;
}
"#,
    )
    .unwrap();

    let cfg = ProtectConfig {
        enabled: true,
        seed: Some(123456789),
    };
    let (asm, _) =
        qed::compile_to_asm(&dir.join("main.qed"), VerifyMode::Hybrid, false, &cfg).unwrap();

    // 1. Magic constant 31337 must NOT appear literally in generated asm!
    assert!(
        !asm.contains("#31337") && !asm.contains(", 31337\n"),
        "constant 31337 leaked in protected asm!"
    );
    // 2. Control Flow Flattening dispatcher and blocks must be present
    assert!(asm.contains("cff_dispatch_"), "missing CFF dispatcher");
    assert!(asm.contains("cff_blk_"), "missing CFF blocks");
    // 3. MBA / XOR decoding instructions must be present
    assert!(
        asm.contains("eor ") || asm.contains("xor "),
        "missing XOR/MBA instructions"
    );

    // 4. Protected binary must compute the exact same result:
    // i in {0, 1, 3, 4} => 4 * (10 + 31337) = 125388
    let (code, out) = compile_and_run(
        &dir,
        "main.qed",
        BuildOptions {
            protect: cfg,
            ..Default::default()
        },
    );
    assert_eq!(code, 0);
    assert_eq!(out, "125388\n");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_protect_strict_verified_and_neural_net_identical_behavior() {
    let dir = temp_test_dir("protect_full");
    let cfg = ProtectConfig {
        enabled: true,
        seed: Some(42),
    };

    // 1. Verified multi-file example with --strict AND --protect
    let bin_ver = bin_path(&dir, "verified_prot");
    let rep = qed::compile_to_binary(
        Path::new("examples/verified/main.qed"),
        &bin_ver,
        &BuildOptions {
            verify_mode: Some(VerifyMode::Strict),
            protect: cfg,
            ..Default::default()
        },
    )
    .unwrap_or_else(|e| panic!("strict+protect failed:\n{}", e));
    assert!(rep.proven_count() >= 10);
    let out_ver = Command::new(&bin_ver).output().unwrap();
    assert!(out_ver.status.success());
    let s_ver = String::from_utf8_lossy(&out_ver.stdout);
    assert!(s_ver.contains("clamp(150, 0, 100) = 100"));
    assert!(s_ver.contains("count_up(10) = 10"));

    // 2. XOR neural network (floats + structs + loops + C FFI) with --protect!
    let bin_nn = bin_path(&dir, "xor_prot");
    qed::compile_to_binary(
        Path::new("examples/neural_net/xor_net.qed"),
        &bin_nn,
        &BuildOptions {
            protect: cfg,
            link_flags: vec!["-lm".to_string()],
            ..Default::default()
        },
    )
    .unwrap_or_else(|e| panic!("xor_net+protect failed:\n{}", e));
    let out_nn = Command::new(&bin_nn).output().unwrap();
    assert!(
        out_nn.status.success(),
        "protected XOR NN failed:\n{}",
        String::from_utf8_lossy(&out_nn.stdout)
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_bitwise_hex_binary_chars_and_u8_buffers() {
    let dir = temp_test_dir("bitwise_u8");
    fs::write(
        dir.join("main.qed"),
        r#"
const MASK: int = 0xFF;
const FLAGS = 0b1010_0101;

fn main() -> int {
    let x = (0x1234 & MASK) | (1 << 8);
    let y = (FLAGS ^ 0xFF) & MASK;
    let z = (~0) & 0xF;
    let sh = 64 >> 2;
    x |= 0x400;
    println(x, y, z, sh, 'A');

    // Byte-packed *u8 buffer (1 byte per element)
    let buf = new u8[4];
    buf[0] = 'H' as u8;
    buf[1] = 'i' as u8;
    buf[2] = '!' as u8;
    buf[3] = 0 as u8;
    println(buf as str);
    free(buf);
    return 0;
}
"#,
    )
    .unwrap();

    let (code, out) = compile_and_run(&dir, "main.qed", BuildOptions::default());
    assert_eq!(code, 0);
    // 0x34=52, | 256 = 308, | 1024 = 1332; 0b10100101^0xFF = 0b01011010 = 90; ~0&0xF=15; 64>>2=16; 'A'=65
    assert_eq!(out, "1332 90 15 16 65\nHi!\n");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_enum_and_exhaustive_match() {
    let dir = temp_test_dir("enum_match");
    fs::write(
        dir.join("main.qed"),
        r#"
enum Status {
    Ok = 0,
    Warn = 10,
    Err,
}

fn describe(s: Status) -> str {
    match s {
        Status.Ok => { return "ok"; }
        Status.Warn => { return "warn"; }
        Status.Err => { return "err"; }
    }
    return "unreachable";
}

fn main() -> int {
    println(describe(Status.Ok), describe(Status.Warn), describe(Status.Err), Status.Err as int);
    match "hello" {
        "world" => { println("bad"); }
        "hello" => { println("matched str"); }
        _ => { println("other"); }
    }
    return 0;
}
"#,
    )
    .unwrap();

    let (code, out) = compile_and_run(&dir, "main.qed", BuildOptions::default());
    assert_eq!(code, 0);
    assert_eq!(out, "ok warn err 11\nmatched str\n");

    // Non-exhaustive enum match must fail with E0319!
    fs::write(
        dir.join("bad.qed"),
        r#"
enum Color { Red, Green, Blue }
fn main() -> int {
    let c = Color.Red;
    match c {
        Color.Red => { println("r"); }
        Color.Green => { println("g"); }
    }
    return 0;
}
"#,
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("bad.qed"), VerifyMode::Hybrid, true)
        .expect_err("non-exhaustive enum match must be rejected");
    assert_eq!(err.code, "E0319");
    assert!(err.message.contains("Blue"), "err: {}", err.message);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_safe_slices_and_formal_bounds_proofs() {
    let dir = temp_test_dir("slice_bounds");
    fs::write(
        dir.join("ok.qed"),
        r#"
fn sum_slice(a: int[]) -> int {
    let total = 0;
    let i = 0;
    while i < a.len
        invariant i >= 0 && i <= a.len
    {
        total += a[i];
        i += 1;
    }
    return total;
}

fn main() -> int {
    let a = [10, 20, 30, 40];
    prove(a.len == 4);
    println(sum_slice(a), a[0], a[3]);
    free(a);
    return 0;
}
"#,
    )
    .unwrap();

    // Must pass --strict with ZERO runtime bounds checks!
    let report = qed::verify_file(&dir.join("ok.qed"), VerifyMode::Strict, true)
        .unwrap_or_else(|e| panic!("strict bounds proof failed:\n{}", e));
    assert_eq!(report.runtime_count(), 0);
    assert!(report.proven_count() >= 5);

    let (code, out) = compile_and_run(
        &dir,
        "ok.qed",
        BuildOptions {
            verify_mode: Some(VerifyMode::Strict),
            ..Default::default()
        },
    );
    assert_eq!(code, 0);
    assert_eq!(out, "100 10 40\n");

    // Off-by-one bug `a[a.len]` must be disproven with E0405 + counterexample!
    fs::write(
        dir.join("oob.qed"),
        r#"
fn bad_read(a: int[]) -> int {
    return a[a.len];
}
fn main() -> int { return 0; }
"#,
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("oob.qed"), VerifyMode::Hybrid, true)
        .expect_err("off-by-one a[a.len] must fail at compile time!");
    assert_eq!(err.code, "E0405");
    assert!(err.counterexample.is_some());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_std_library_and_wordcount_cli_with_argv() {
    let dir = temp_test_dir("std_wc");

    // 1. Test std/fs, std/str, std/math together
    let sample_file = dir.join("sample.txt");
    fs::write(&sample_file, "hello qed world\nsecond line here\n").unwrap();

    let bin = bin_path(&dir, "wc_bin");
    qed::compile_to_binary(
        Path::new("examples/wordcount/main.qed"),
        &bin,
        &BuildOptions {
            verify_mode: Some(VerifyMode::Strict),
            protect: ProtectConfig {
                enabled: true,
                seed: Some(777),
            },
            ..Default::default()
        },
    )
    .unwrap_or_else(|e| panic!("wordcount --strict --safe failed:\n{}", e));

    let output = Command::new(&bin).arg(&sample_file).output().unwrap();
    assert!(output.status.success(), "wc failed: {:?}", output);
    let stdout = String::from_utf8_lossy(&output.stdout).replace("\r\n", "\n");
    // "hello qed world\nsecond line here\n" => 2 lines, 6 words, 33 bytes, checksum=41
    assert_eq!(stdout, "lines: 2 words: 6 bytes: 33 checksum: 41\n");

    // 2. Test std/str & std/math
    fs::write(
        dir.join("std_demo.qed"),
        r#"
import std/str as s;
import std/math;
import std/fs;

fn main() -> int {
    let joined = s.concat("QED-", "v0.2");
    println(joined, s.len(joined), s.starts_with(joined, "QED"), s.contains(joined, "0.2"));
    println(s.to_int("420") + math.clamp_i(99, 0, 10));
    free(joined as ptr);
    return 0;
}
"#,
    )
    .unwrap();
    let (code, out) = compile_and_run(
        &dir,
        "std_demo.qed",
        BuildOptions {
            link_flags: vec!["-lm".to_string()],
            ..Default::default()
        },
    );
    assert_eq!(code, 0);
    assert_eq!(out, "QED-v0.2 8 true true\n430\n");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_x86_64_linux_asm_generation_and_safe_mode() {
    let cfg = ProtectConfig {
        enabled: true,
        seed: Some(99),
    };
    let (asm, rep) = qed::compile_to_asm_for_target(
        Path::new("examples/wordcount/main.qed"),
        Target::X86_64Linux,
        VerifyMode::Strict,
        false,
        &cfg,
    )
    .unwrap_or_else(|e| panic!("x86_64-linux asm generation failed:\n{}", e));

    assert!(rep.proven_count() >= 6);
    assert!(asm.contains(".intel_syntax noprefix"));
    assert!(asm.contains(".globl main"));
    assert!(asm.contains(".section .note.GNU-stack"));
    assert!(asm.contains("call calloc@PLT"));
    // A failure goes to stderr through the runtime, never through `printf`.
    assert!(asm.contains("call qed_rt_fail@PLT"));
    assert!(asm.contains(".Lcff_dispatch_"));
}

#[test]
fn test_optimizer_folding_strength_reduction_and_no_opt_equivalence() {
    let dir = temp_test_dir("opt_pass");
    fs::write(
        dir.join("main.qed"),
        r#"
fn compute(x: int) -> int {
    let c = (10 + 20) * 3;
    let scaled = x * 8;
    if 2 + 2 == 5 {
        println("DEAD_BRANCH_NEVER_EMITTED");
        return -1;
    }
    return c + scaled + (x * 1) + 0;
    println("UNREACHABLE_AFTER_RETURN");
}

fn main() -> int {
    println(compute(5));
    return 0;
}
"#,
    )
    .unwrap();

    let (opt_asm, _) = qed::compile_to_asm_with_opt(
        &dir.join("main.qed"),
        Target::host(),
        VerifyMode::Hybrid,
        false,
        &OptConfig { enabled: true },
        &ProtectConfig::default(),
    )
    .unwrap();

    assert!(
        !opt_asm.contains("DEAD_BRANCH_NEVER_EMITTED"),
        "constant false branch was not eliminated!"
    );
    assert!(
        !opt_asm.contains("UNREACHABLE_AFTER_RETURN"),
        "dead code after return was not eliminated!"
    );
    assert!(
        !opt_asm.contains("mul ") && !opt_asm.contains("imul "),
        "expected x * 8 to be strength-reduced (no mul/imul instruction)!"
    );
    assert!(
        opt_asm.contains("lsl") || opt_asm.contains("shl"),
        "expected shift instruction for x * 8!"
    );

    let (c1, out_opt) = compile_and_run(&dir, "main.qed", BuildOptions::default());
    let (c2, out_no_opt) = compile_and_run(
        &dir,
        "main.qed",
        BuildOptions {
            opt: OptConfig { enabled: false },
            ..Default::default()
        },
    );
    assert_eq!(c1, 0);
    assert_eq!(c2, 0);
    assert_eq!(out_opt, "135\n");
    assert_eq!(out_opt, out_no_opt);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_safe_v2_encrypts_strings_and_hides_symbols_in_binary() {
    let dir = temp_test_dir("safe_v2");
    fs::write(
        dir.join("main.qed"),
        r#"
fn super_secret_internal_validator(k: int) -> int {
    return (k * 13) + 7;
}

fn emit_token() -> str {
    return "QED_SUPER_SECRET_TOKEN_998877";
}

fn main() -> int {
    // Call twice to verify lazy in-place decryption is idempotent!
    let t1 = emit_token();
    let t2 = emit_token();
    let v = super_secret_internal_validator(100);
    println(t1, t2 == t1, v);
    return 0;
}
"#,
    )
    .unwrap();

    let hardened = bin_path(&dir, "hardened_app");
    qed::compile_to_binary(
        &dir.join("main.qed"),
        &hardened,
        &BuildOptions {
            protect: ProtectConfig {
                enabled: true,
                seed: Some(2026),
            },
            ..Default::default()
        },
    )
    .unwrap_or_else(|e| panic!("safe v2 compile failed:\n{}", e));

    let bytes = fs::read(&hardened).expect("failed to read hardened binary");
    let secret_str = b"QED_SUPER_SECRET_TOKEN_998877";
    let secret_fn = b"super_secret_internal_validator";
    assert!(
        !bytes.windows(secret_str.len()).any(|w| w == secret_str),
        "plaintext secret string leaked into --safe binary!"
    );
    assert!(
        !bytes.windows(secret_fn.len()).any(|w| w == secret_fn),
        "internal function symbol name leaked into --safe binary!"
    );

    let out = Command::new(&hardened).output().expect("failed to run hardened binary");
    assert!(out.status.success(), "hardened binary crashed: {:?}", out);
    let stdout = String::from_utf8_lossy(&out.stdout).replace("\r\n", "\n");
    assert_eq!(stdout, "QED_SUPER_SECRET_TOKEN_998877 true 1307\n");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_smart_memory_raii_auto_drop_deep_struct_and_conditional_free() {
    let dir = temp_test_dir("smart_raii");
    fs::write(
        dir.join("main.qed"),
        r#"
struct Bag {
    items: int[];
    own raw: *int;
    tag: int;
}

fn make_bag(tag: int) -> *Bag {
    let items = [10, 20, 30];
    let raw = new int[2];
    raw[0] = tag;
    raw[1] = tag * 2;
    return new Bag { items: items, raw: raw, tag: tag };
}

fn consume_slice(own s: int[]) -> int {
    return s[0] + s[1];
}

fn test_cond_free(do_free: bool) -> int {
    let a = [7, 8, 9];
    let res = a[0] + a[2];
    if do_free {
        free(a);
    }
    return res;
}

fn main() -> int {
    // Deep struct auto-drop (no manual free needed!)
    let b = make_bag(5);
    let total = b.items[0] + b.items[1] + b.items[2] + b.raw[0] + b.raw[1];

    // Move + own parameter consumption
    let s1 = [100, 200];
    let s2 = move s1;
    let c = consume_slice(s2);

    // Reassignment drops old owned value automatically without leaking
    let buf = [1, 2];
    buf = [3, 4, 5];
    let r = buf[0] + buf[2];

    // Conditional free must neither leak nor double-free!
    let cf1 = test_cond_free(true);
    let cf2 = test_cond_free(false);

    println(total, c, r, cf1, cf2);
    return 0;
}
"#,
    )
    .unwrap();

    // Test both normal mode and --safe (with zeroize before free!)
    let (c1, out1) = compile_and_run(&dir, "main.qed", BuildOptions::default());
    assert_eq!(c1, 0);
    assert_eq!(out1, "75 300 8 16 16\n");

    let (c2, out2) = compile_and_run(
        &dir,
        "main.qed",
        BuildOptions {
            protect: ProtectConfig {
                enabled: true,
                seed: Some(123),
            },
            ..Default::default()
        },
    );
    assert_eq!(c2, 0);
    assert_eq!(out2, "75 300 8 16 16\n");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_defer_lifo_on_return_break_and_continue() {
    let dir = temp_test_dir("defer_lifo");
    fs::write(
        dir.join("main.qed"),
        r#"
fn early_ret() -> int {
    let arr = [40, 2];
    defer println("D1");
    defer println("D2");
    if arr[0] == 40 {
        defer println("D3");
        return arr[0] + arr[1];
    }
    return 0;
}

fn main() -> int {
    let v = early_ret();
    println("RET", v);

    for (let i = 0; i < 3; i += 1) {
        defer println("L", i);
        if i == 1 {
            continue;
        }
        if i == 2 {
            break;
        }
        println("B", i);
    }
    return 0;
}
"#,
    )
    .unwrap();

    let (code, out) = compile_and_run(&dir, "main.qed", BuildOptions::default());
    assert_eq!(code, 0);
    // early_ret runs D3, D2, D1 in LIFO order before returning 42;
    // loop runs: B 0, L 0 (normal), L 1 (continue), L 2 (break)
    assert_eq!(out, "D3\nD2\nD1\nRET 42\nB 0\nL 0\nL 1\nL 2\n");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_arena_bump_allocator_multichunk_and_safe_zeroize() {
    let dir = temp_test_dir("arena_bump");
    fs::write(
        dir.join("main.qed"),
        r#"
struct Node {
    val: int;
    next: *Node;
}

fn run_arena() -> int {
    let sum = 0;
    arena scratch {
        // Allocate > 100KB across multiple chunks (default chunk = 64KB)
        let head: *Node = null;
        for (let i = 0; i < 5000; i += 1) {
            let n = new Node { val: i, next: head };
            head = n;
        }
        let cur = head;
        while cur != null {
            sum += cur.val;
            cur = cur.next;
        }

        // Also allocate slices & raw arrays in the same arena
        let sl = [1, 2, 3, 4];
        prove(sl.len == 4);
        let big = make int[2000];
        big[1999] = 77;
        sum += sl[0] + sl[3] + big[1999];
    }
    return sum;
}

fn main() -> int {
    println(run_arena());
    return 0;
}
"#,
    )
    .unwrap();

    // Verify in --strict mode + run normal AND --safe (arena zeroize!)
    let (c1, out1) = compile_and_run(
        &dir,
        "main.qed",
        BuildOptions {
            verify_mode: Some(VerifyMode::Strict),
            ..Default::default()
        },
    );
    assert_eq!(c1, 0);
    // sum(0..5000) = 4999*5000/2 = 12497500; + 1 + 4 + 77 = 12497582
    assert_eq!(out1, "12497582\n");

    let (c2, out2) = compile_and_run(
        &dir,
        "main.qed",
        BuildOptions {
            verify_mode: Some(VerifyMode::Strict),
            protect: ProtectConfig {
                enabled: true,
                seed: Some(909),
            },
            ..Default::default()
        },
    );
    assert_eq!(c2, 0);
    assert_eq!(out2, "12497582\n");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_compile_time_memory_safety_errors_uaf_double_free_and_arena_escape() {
    let dir = temp_test_dir("mem_errors");

    // 1. Use-After-Free (E0406)
    fs::write(
        dir.join("uaf.qed"),
        r#"
fn main() -> int {
    let a = [1, 2, 3];
    free(a);
    return a[0];
}
"#,
    )
    .unwrap();
    let e_uaf = qed::verify_file(&dir.join("uaf.qed"), VerifyMode::Hybrid, true)
        .expect_err("use-after-free must fail at compile time");
    assert_eq!(e_uaf.code, "E0406");

    // 2. Use-After-Move (E0406)
    fs::write(
        dir.join("uam.qed"),
        r#"
fn main() -> int {
    let a = [1, 2, 3];
    let b = move a;
    return a[0] + b[0];
}
"#,
    )
    .unwrap();
    let e_uam = qed::verify_file(&dir.join("uam.qed"), VerifyMode::Hybrid, true)
        .expect_err("use-after-move must fail at compile time");
    assert_eq!(e_uam.code, "E0406");

    // 3. Double-Free (E0407)
    fs::write(
        dir.join("dfree.qed"),
        r#"
fn main() -> int {
    let a = [1, 2, 3];
    free(a);
    free(a);
    return 0;
}
"#,
    )
    .unwrap();
    let e_df = qed::verify_file(&dir.join("dfree.qed"), VerifyMode::Hybrid, true)
        .expect_err("double-free must fail at compile time");
    assert_eq!(e_df.code, "E0407");

    // 4. Arena Escape via return (E0408)
    fs::write(
        dir.join("esc_ret.qed"),
        r#"
fn leak() -> int[] {
    arena tmp {
        let a = [1, 2, 3];
        return a;
    }
    return [0];
}
fn main() -> int { return 0; }
"#,
    )
    .unwrap();
    let e_esc1 = qed::verify_file(&dir.join("esc_ret.qed"), VerifyMode::Hybrid, true)
        .expect_err("returning arena slice must fail with E0408");
    assert_eq!(e_esc1.code, "E0408");

    // 5. Arena Escape via outer variable assignment (E0408)
    fs::write(
        dir.join("esc_var.qed"),
        r#"
fn main() -> int {
    let outer: *int = null;
    arena tmp {
        let inner = new int[4];
        outer = inner;
    }
    return outer[0];
}
"#,
    )
    .unwrap();
    let e_esc2 = qed::verify_file(&dir.join("esc_var.qed"), VerifyMode::Hybrid, true)
        .expect_err("assigning arena pointer to outer variable must fail with E0408");
    assert_eq!(e_esc2.code, "E0408");

    // 6. Manual free of arena allocation (E0407)
    fs::write(
        dir.join("free_arena.qed"),
        r#"
fn main() -> int {
    arena tmp {
        let a = [1, 2, 3];
        free(a);
    }
    return 0;
}
"#,
    )
    .unwrap();
    let e_fa = qed::verify_file(&dir.join("free_arena.qed"), VerifyMode::Hybrid, true)
        .expect_err("manual free of arena allocation must fail with E0407");
    assert_eq!(e_fa.code, "E0407");

    // 7. Freeing a borrowed alias of an owned variable (E0407)
    fs::write(
        dir.join("free_alias.qed"),
        r#"
fn main() -> int {
    let head = [1, 2, 3];
    let alias = head;
    free(alias);
    return 0;
}
"#,
    )
    .unwrap();
    let e_alias = qed::verify_file(&dir.join("free_alias.qed"), VerifyMode::Hybrid, true)
        .expect_err("freeing borrowed alias must fail with E0407");
    assert_eq!(e_alias.code, "E0407");

    // 8. Escaping borrow into outer variable (E0406)
    fs::write(
        dir.join("escape_outer.qed"),
        r#"
fn main() -> int {
    let keep = new float[4];
    {
        let a = new float[4];
        a[0] = 42.5;
        keep = a;
    }
    println(keep[0]);
    return 0;
}
"#,
    )
    .unwrap();
    let e_outer = qed::verify_file(&dir.join("escape_outer.qed"), VerifyMode::Hybrid, true)
        .expect_err("storing inner borrow into outer variable must fail with E0406");
    assert_eq!(e_outer.code, "E0406");

    // 9. Dangling alias after owner freed or overwritten (E0406)
    fs::write(
        dir.join("dangling_alias.qed"),
        r#"
fn main() -> int {
    let a = [10, 20];
    let b = a;
    free(a);
    return b[0];
}
"#,
    )
    .unwrap();
    let e_dang = qed::verify_file(&dir.join("dangling_alias.qed"), VerifyMode::Hybrid, true)
        .expect_err("reading alias after owner freed must fail with E0406");
    assert_eq!(e_dang.code, "E0406");

    // 10. Returning borrowed alias / local slice.ptr (E0406)
    fs::write(
        dir.join("ret_borrow.qed"),
        r#"
fn bad_ret() -> *int {
    let a = [1, 2, 3];
    return a.ptr;
}
fn main() -> int { return 0; }
"#,
    )
    .unwrap();
    let e_rb = qed::verify_file(&dir.join("ret_borrow.qed"), VerifyMode::Hybrid, true)
        .expect_err("returning pointer into local owned slice must fail with E0406");
    assert_eq!(e_rb.code, "E0406");

    // 11. Using local after moving it into a struct field (E0406)
    fs::write(
        dir.join("uam_field.qed"),
        r#"
struct View { p: *float; }
fn fill(v: *View) -> float {
    let tmp = new float[4];
    tmp[0] = 3.5;
    v.p = tmp;
    return tmp[0];
}
fn main() -> int { return 0; }
"#,
    )
    .unwrap();
    let e_uam_f = qed::verify_file(&dir.join("uam_field.qed"), VerifyMode::Hybrid, true)
        .expect_err("reading local after moving it into struct field must fail with E0406");
    assert_eq!(e_uam_f.code, "E0406");

    // 12. Storing non-moving borrow alias into external struct field (E0406)
    fs::write(
        dir.join("borrow_into_field.qed"),
        r#"
struct View { p: *float; }
fn fill(v: *View) {
    let tmp = new float[4];
    let alias = tmp;
    v.p = alias;
}
fn main() -> int { return 0; }
"#,
    )
    .unwrap();
    let e_bf = qed::verify_file(&dir.join("borrow_into_field.qed"), VerifyMode::Hybrid, true)
        .expect_err("storing borrowed alias into external struct field must fail with E0406");
    assert_eq!(e_bf.code, "E0406");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_move_to_outer_var_field_transfer_and_own_field_overwrite_drop() {
    let dir = temp_test_dir("mem_fixes");
    fs::write(
        dir.join("main.qed"),
        r#"
struct Holder {
    own p: *float;
    items: int[];
}

fn fill_holder(h: *Holder) {
    let tmp = new float[4];
    tmp[0] = 123.5;
    h.p = tmp; // moves ownership into h.p (old h.p dropped, tmp NOT freed on return!)
}

fn main() -> int {
    // 1. Explicit `keep = move a;` safely transfers ownership out of inner scope
    let keep = new float[4];
    keep[0] = 1.0;
    {
        let a = new float[4];
        a[0] = 77.25;
        keep = move a;
    }

    // 2. Field transfer from helper + clobbering allocation to prove no UAF!
    let h = new Holder { p: new float[4], items: [1, 2] };
    fill_holder(h);
    let clobber = new float[4];
    clobber[0] = 999.0;
    let after_fill = h.p[0];

    // 3. Overwriting own pointer & slice fields in a loop drops old values (no leak!)
    for (let i = 0; i < 500; i += 1) {
        let next = new float[8];
        next[0] = (i as float) + 0.5;
        h.p = next;
        h.items = [i, i + 1];
    }

    // 4. Self-assignment of own field must NOT UAF!
    h.p = h.p;

    println(keep[0], after_fill, h.p[0], h.items[0], h.items[1], clobber[0]);
    return 0;
}
"#,
    )
    .unwrap();

    // Verify generated asm for `main` drops old fields on overwrite (contains `_free` / `free@PLT`)
    let (asm, _) = qed::compile_to_asm(
        &dir.join("main.qed"),
        VerifyMode::Hybrid,
        false,
        &ProtectConfig::default(),
    )
    .unwrap();
    let free_calls = asm.matches("bl _free").count()
        + asm.matches("call free@PLT").count()
        + asm.matches("call free\n").count();
    assert!(
        free_calls >= 4,
        "expected field overwrite drops to emit free calls, found only {}",
        free_calls
    );

    let (c1, out1) = compile_and_run(&dir, "main.qed", BuildOptions::default());
    assert_eq!(c1, 0);
    assert_eq!(out1, "77.25 123.5 499.5 499 500 999\n");

    let (c2, out2) = compile_and_run(
        &dir,
        "main.qed",
        BuildOptions {
            protect: ProtectConfig {
                enabled: true,
                seed: Some(777),
            },
            ..Default::default()
        },
    );
    assert_eq!(c2, 0);
    assert_eq!(out2, "77.25 123.5 499.5 499 500 999\n");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_for_range_and_for_in_auto_proven_strict_bounds() {
    let dir = temp_test_dir("for_in_strict");
    fs::write(
        dir.join("main.qed"),
        r#"
fn sum_range(arr: int[]) -> int {
    let total = 0;
    for i in 0..arr.len {
        total += arr[i];
    }
    return total;
}

fn sum_elems(arr: int[]) -> int {
    let total = 0;
    for x in arr {
        if x == 20 {
            continue;
        }
        total += x;
    }
    return total;
}

fn main() -> int {
    let nums = [10, 20, 30, 40];
    let empty_sum = 0;
    for i in 5..2 {
        empty_sum += i;
    }
    println(sum_range(nums), sum_elems(nums), empty_sum);
    return 0;
}
"#,
    )
    .unwrap();

    // Must pass --strict with ZERO runtime bounds checks!
    let report = qed::verify_file(&dir.join("main.qed"), VerifyMode::Strict, true)
        .unwrap_or_else(|e| panic!("for-in strict proof failed:\n{}", e));
    assert_eq!(report.runtime_count(), 0);
    assert!(report.proven_count() >= 4);

    let (code, out) = compile_and_run(
        &dir,
        "main.qed",
        BuildOptions {
            verify_mode: Some(VerifyMode::Strict),
            ..Default::default()
        },
    );
    assert_eq!(code, 0);
    assert_eq!(out, "100 80 0\n");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_impl_methods_chaining_strings_fstrings_and_arena() {
    let dir = temp_test_dir("impl_fstr");
    fs::write(
        dir.join("main.qed"),
        r#"
struct Vec2 {
    x: float;
    y: float;
}

impl Vec2 {
    fn len_sq(self) -> float {
        return self.x * self.x + self.y * self.y;
    }

    fn scale(self, k: float) {
        self.x *= k;
        self.y *= k;
    }

    fn add(self, other: *Vec2) -> *Vec2 {
        return new Vec2 { x: self.x + other.x, y: self.y + other.y };
    }
}

fn main() -> int {
    let a = new Vec2 { x: 1.5, y: 2.0 };
    let b = new Vec2 { x: 1.5, y: 2.0 };
    let c = a.add(b); // (3.0, 4.0)
    let lsq = c.len_sq(); // 25.0
    a.scale(2.0);

    let name = "QED";
    let joined = "Hello, " + name + "!";
    let msg = f"{joined} len={joined.len} lsq={lsq} ok={a.x == 3.0} {{braces}}";
    println(msg);

    arena scratch {
        let s = f"arena:{40 + 2}:" + name;
        println(s, s.len);
    }
    return 0;
}
"#,
    )
    .unwrap();

    let (c1, out1) = compile_and_run(&dir, "main.qed", BuildOptions::default());
    assert_eq!(c1, 0);
    assert_eq!(
        out1,
        "Hello, QED! len=11 lsq=25 ok=true {braces}\narena:42:QED 12\n"
    );

    // Also verify with --safe (string encryption + arena zeroize!)
    let (c2, out2) = compile_and_run(
        &dir,
        "main.qed",
        BuildOptions {
            protect: ProtectConfig {
                enabled: true,
                seed: Some(314),
            },
            ..Default::default()
        },
    );
    assert_eq!(c2, 0);
    assert_eq!(out2, out1);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_generics_monomorphization_and_std_vec() {
    let dir = temp_test_dir("generics_vec");
    fs::write(
        dir.join("main.qed"),
        r#"
import std/vec;

struct Point {
    x: int;
    y: int;
}

struct Pair<A, B> {
    first: A;
    second: B;
}

fn pick_second<T>(a: T, b: T) -> T {
    return b;
}

fn main() -> int {
    let p = new Pair<int, float> { first: 7, second: 3.5 };
    let chosen = pick_second<int>(10, 99);

    // Generic Vec<int> growing past initial capacity (8 -> 16 -> 32)
    let vi = vec.new_vec<int>();
    for i in 0..20 {
        vi.push(i * 10);
    }
    let last = vi.pop(); // 190

    // Generic Vec<float>
    let vf = vec.new_vec<float>();
    vf.push(1.25);
    vf.push(2.75);

    // Cross-module generic Vec<*Point>
    let vp = vec.new_vec<*Point>();
    let pt = new Point { x: 11, y: 22 };
    vp.push(pt);
    let got = vp.get(0);

    println(f"pair=({p.first},{p.second}) pick={chosen} vi.len={vi.len} last={last} v5={vi.get(5)} vf={vf.get(0) + vf.get(1)} pt=({got.x},{got.y})");
    return 0;
}
"#,
    )
    .unwrap();

    let (code, out) = compile_and_run(&dir, "main.qed", BuildOptions::default());
    assert_eq!(code, 0);
    assert_eq!(
        out,
        "pair=(7,3.5) pick=99 vi.len=19 last=190 v5=50 vf=4 pt=(11,22)\n"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_prover_negative_alloc_null_deref_and_defer_double_free() {
    let dir = temp_test_dir("prover_null_neg");

    // 1. Negative allocation length -> E0405
    fs::write(
        dir.join("neg_alloc.qed"),
        r#"
fn main() -> int {
    let a = make int[-5];
    return a.len;
}
"#,
    )
    .unwrap();
    let e_neg = qed::verify_file(&dir.join("neg_alloc.qed"), VerifyMode::Hybrid, true)
        .expect_err("negative slice length must fail with E0405");
    assert_eq!(e_neg.code, "E0405");

    // 2. Direct null pointer dereference -> E0409
    fs::write(
        dir.join("null_deref.qed"),
        r#"
struct Box { x: int; }
fn main() -> int {
    let b: *Box = null;
    return b.x;
}
"#,
    )
    .unwrap();
    let e_null = qed::verify_file(&dir.join("null_deref.qed"), VerifyMode::Hybrid, true)
        .expect_err("dereferencing known-null pointer must fail with E0409");
    assert_eq!(e_null.code, "E0409");

    // 3. Guarded `if p == null { return 0; } return p.x;` must pass!
    fs::write(
        dir.join("null_ok.qed"),
        r#"
struct Box { x: int; }
fn read_or_zero(b: *Box) -> int {
    if b == null {
        return 0;
    }
    return b.x;
}
fn main() -> int {
    let b = new Box { x: 42 };
    println(read_or_zero(null), read_or_zero(b));
    return 0;
}
"#,
    )
    .unwrap();
    let (code, out) = compile_and_run(&dir, "null_ok.qed", BuildOptions::default());
    assert_eq!(code, 0);
    assert_eq!(out, "0 42\n");

    // 4. Defer double-free must NOT be silently swallowed -> E0407!
    fs::write(
        dir.join("defer_df.qed"),
        r#"
fn main() -> int {
    let a = [1, 2, 3];
    defer free(a);
    free(a);
    return 0;
}
"#,
    )
    .unwrap();
    let e_ddf = qed::verify_file(&dir.join("defer_df.qed"), VerifyMode::Hybrid, true)
        .expect_err("defer double-free must fail with E0407");
    assert_eq!(e_ddf.code, "E0407");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_optimizer_tail_recursion_o1_stack_and_accumulator_tco() {
    let dir = temp_test_dir("opt_tco");
    fs::write(
        dir.join("main.qed"),
        r#"
fn sum_tail(n: int, acc: int) -> int {
    if n <= 0 { return acc; }
    return sum_tail(n - 1, acc + (n ^ 7));
}

fn gcd(a: int, b: int) -> int {
    if b == 0 { return a; }
    return gcd(b, a % b);
}

fn fact(n: int) -> int {
    if n <= 1 { return 1; }
    return n * fact(n - 1);
}

fn fib(n: int) -> int {
    if n <= 1 { return n; }
    return fib(n - 1) + fib(n - 2);
}

fn main() -> int {
    // 500,000 depth would easily overflow a thread stack without TCO!
    println(sum_tail(500000, 0), gcd(1071, 462), fact(12), fib(20));
    return 0;
}
"#,
    )
    .unwrap();

    let (opt_asm, _) = qed::compile_to_asm_with_opt(
        &dir.join("main.qed"),
        Target::host(),
        VerifyMode::Hybrid,
        false,
        &OptConfig { enabled: true },
        &ProtectConfig::default(),
    )
    .unwrap();

    // Verify sum_tail, gcd, and fact were converted into iterative loops with zero self-calls
    for fn_name in ["sum_tail", "gcd", "fact"] {
        let marker = format!("__{}:", fn_name);
        let start = opt_asm
            .find(&marker)
            .unwrap_or_else(|| panic!("missing function {} in asm", fn_name));
        let rest = &opt_asm[start + marker.len()..];
        let body = rest.split("\n\n").next().unwrap_or(rest);
        assert!(
            !body.contains(&format!("bl _qed_m0_main__{}", fn_name))
                && !body.contains(&format!("call qed_m0_main__{}", fn_name)),
            "expected {} to have self-recursion eliminated by TCO!\n{}",
            fn_name,
            body
        );
    }

    let (code, out_opt) = compile_and_run(&dir, "main.qed", BuildOptions::default());
    assert_eq!(code, 0);
    // sum(n ^ 7 for n in 1..=500000) = 500000*499999/2 - (0^7) + (500000^7) = 125000250000
    assert_eq!(out_opt, "125000250000 21 479001600 6765\n");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_optimizer_inlining_early_returns_branchless_and_eval_order() {
    let dir = temp_test_dir("opt_inline_csel");
    fs::write(
        dir.join("main.qed"),
        r#"
fn clamp(x: int, lo: int, hi: int) -> int {
    if x < lo { return lo; }
    if x > hi { return hi; }
    return x;
}

fn mix(a: int, b: int) -> int {
    return ((a * 31 + b) ^ (a >> 3)) & 0xFFFF;
}

fn bump(arr: *int, idx: int, delta: int) -> int {
    arr[idx] += delta;
    return arr[idx];
}

fn main() -> int {
    let acc = 12345;
    for (let i = 0; i < 1000; i += 1) {
        acc = mix(acc, clamp(i & 255, 50, 200));
    }

    // Verify left-to-right evaluation order is preserved when inlining nested calls with side effects
    let arr = new int[2];
    arr[0] = 10;
    let r = bump(arr, 0, 5) * 100 + bump(arr, 0, 7);
    println(acc, r, arr[0]);
    free(arr);
    return 0;
}
"#,
    )
    .unwrap();

    let (opt_asm, _) = qed::compile_to_asm_with_opt(
        &dir.join("main.qed"),
        Target::host(),
        VerifyMode::Hybrid,
        false,
        &OptConfig { enabled: true },
        &ProtectConfig::default(),
    )
    .unwrap();

    // Verify `clamp` and `mix` were inlined into `_main` / `main` and branchless select emitted!
    let main_marker = if cfg!(all(target_arch = "x86_64", target_os = "linux"))
        || cfg!(all(target_arch = "x86_64", target_os = "windows"))
    {
        "\nmain:\n"
    } else {
        "\n_main:\n"
    };
    let main_asm = opt_asm
        .split(main_marker)
        .nth(1)
        .expect("missing main in asm");
    assert!(
        !main_asm.contains("__clamp") && !main_asm.contains("__mix"),
        "expected clamp and mix to be inlined into main!"
    );
    assert!(
        main_asm.contains("csel ") || main_asm.contains("cmov"),
        "expected branchless csel/cmov for inlined clamp!"
    );

    let (c1, out_opt) = compile_and_run(&dir, "main.qed", BuildOptions::default());
    let (c2, out_no_opt) = compile_and_run(
        &dir,
        "main.qed",
        BuildOptions {
            opt: OptConfig { enabled: false },
            ..Default::default()
        },
    );
    assert_eq!(c1, 0);
    assert_eq!(c2, 0);
    assert_eq!(out_opt, out_no_opt);
    // bump #1: 10+5=15, bump #2: 15+7=22 => 15*100 + 22 = 1522, arr[0] = 22
    assert!(out_opt.ends_with(" 1522 22\n"), "got: {}", out_opt);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_optimizer_regalloc_spilling_floats_and_matmul_equivalence() {
    let dir = temp_test_dir("opt_regalloc");
    fs::write(
        dir.join("main.qed"),
        r#"
fn leaf_many_regs(a: int, b: int, c: int, d: int, e: float, f: float) -> float {
    let i0 = a + 1; let i1 = b + 2; let i2 = c + 3; let i3 = d + 4;
    let i4 = i0 + i1; let i5 = i2 + i3; let i6 = i4 * 2; let i7 = i5 * 3;
    let i8 = i6 - i7; let i9 = i8 + a; let i10 = i9 + b; let i11 = i10 + c;
    let i12 = i11 + d; let i13 = i12 + i0; let i14 = i13 + i1; let i15 = i14 + i2;
    let f0 = e + 1.0; let f1 = f + 2.0; let f2 = f0 * f1; let f3 = f2 - e;
    let f4 = f3 + f; let f5 = f4 * 0.5; let f6 = f5 + f0; let f7 = f6 - f1;
    let f8 = f7 + f2; let f9 = f8 + f3; let f10 = f9 + f4; let f11 = f10 + f5;
    return f11 + ((i0 + i1 + i2 + i3 + i4 + i5 + i6 + i7 + i8 + i9 + i10 + i11 + i12 + i13 + i14 + i15) as float);
}

fn nonleaf_preserves_regs(n: int, x: float) -> float {
    let a = n + 1;
    let b = n * 2;
    let c = n * 3;
    let d = n + 4;
    let f0 = x * 1.5;
    let f1 = x + 2.5;
    let f2 = x - 0.5;
    let f3 = x * 2.0;
    let f4 = f0 + f1;
    let f5 = f2 + f3;
    let f6 = f4 * 0.25;
    let f7 = f5 * 0.5;
    let f8 = f6 + f7;
    let sub = leaf_many_regs(a, b, c, d, f0, f1);
    let mat = new float[16];
    for (let i = 0; i < 4; i += 1) {
        for (let j = 0; j < 4; j += 1) {
            mat[i * 4 + j] = ((i + j) as float) * 0.5;
        }
    }
    for (let i = 0; i < 4; i += 1) {
        let row = i * 4;
        for (let j = 0; j < 4; j += 1) {
            mat[row + j] += f8 * ((j + 1) as float);
        }
    }
    let total = sub + mat[0] + mat[15] + f0 + f1 + f2 + f3 + f4 + f5 + f6 + f7 + f8 + ((a + b + c + d) as float);
    free(mat);
    return total;
}

fn main() -> int {
    println(nonleaf_preserves_regs(7, 3.25));
    return 0;
}
"#,
    )
    .unwrap();

    let (c1, out_opt) = compile_and_run(&dir, "main.qed", BuildOptions::default());
    let (c2, out_no_opt) = compile_and_run(
        &dir,
        "main.qed",
        BuildOptions {
            opt: OptConfig { enabled: false },
            ..Default::default()
        },
    );
    assert_eq!(c1, 0);
    assert_eq!(c2, 0);
    assert_eq!(out_opt, out_no_opt);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_x86_64_linux_optimized_codegen_features() {
    let dir = temp_test_dir("opt_x64");
    fs::write(
        dir.join("main.qed"),
        r#"
fn fib(n: int) -> int {
    if n <= 1 { return n; }
    return fib(n - 1) + fib(n - 2);
}

fn clamp(x: int, lo: int, hi: int) -> int {
    if x < lo { return lo; }
    if x > hi { return hi; }
    return x;
}

fn dot(a: *float, b: *float, n: int) -> float {
    let s = 0.0;
    for (let i = 0; i < n; i += 1) {
        s += a[i] * b[i];
    }
    return s;
}

fn main() -> int {
    let x = clamp(fib(10), 0, 100);
    let a = new float[4];
    let b = new float[4];
    println(x, dot(a, b, 4));
    free(a);
    free(b);
    return 0;
}
"#,
    )
    .unwrap();

    let (asm, _) = qed::compile_to_asm_with_opt(
        &dir.join("main.qed"),
        Target::X86_64Linux,
        VerifyMode::Hybrid,
        false,
        &OptConfig { enabled: true },
        &ProtectConfig::default(),
    )
    .unwrap();

    // Verify x86_64 register allocation (callee-saved rbx/r12 + leaf xmm8), shrink-wrap, and cmov
    assert!(asm.contains(".Lsw_body_"), "expected shrink-wrap on x86_64 fib!");
    assert!(asm.contains("push rbx"), "expected callee-saved rbx regalloc on x86_64!");
    assert!(asm.contains("xmm8"), "expected leaf float regalloc (xmm8) on x86_64 dot!");
    assert!(asm.contains("cmov"), "expected branchless cmov on x86_64 clamp!");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_x86_64_windows_asm_generation_and_safe_mode() {
    let dir = temp_test_dir("win64_asm");
    fs::write(
        dir.join("main.qed"),
        r#"
extern fn snprintf(buf: ptr, n: int, fmt: str, ...) -> i32;
fn mix(a: int, b: float, c: int, d: float, e: int) -> int {
    let total = a + c + e;
    let fpart = b + d;
    if fpart > 2.0 {
        total += 1;
    }
    return total;
}

fn main() -> int {
    let r = mix(1, 2.5, 3, 4.5, 5);
    snprintf(null, 0, "%g", 3.5);
    println("win64", r, 3.5, true);
    return r;
}
"#,
    )
    .unwrap();

    // Microsoft x64 / PE64 asm generation works from ANY host OS.
    // (no-opt: keeps `mix` a real call so positional argument passing is visible)
    let (asm, _) = qed::compile_to_asm_with_opt(
        &dir.join("main.qed"),
        Target::X86_64Windows,
        VerifyMode::Hybrid,
        false,
        &OptConfig { enabled: false },
        &ProtectConfig::default(),
    )
    .unwrap();

    // COFF/PE64 format markers, and absence of ELF-isms.
    assert!(asm.contains(".intel_syntax noprefix"));
    assert!(
        asm.contains(".section .rdata,\"dr\""),
        "missing .rdata section:\n{}",
        asm
    );
    assert!(!asm.contains("@PLT"), "Windows asm must not use @PLT");
    assert!(
        !asm.contains(".note.GNU-stack"),
        "Windows asm must not use ELF notes"
    );
    assert!(asm.contains("\nmain:\n"), "PE/COFF symbols strip the underscore");

    // Microsoft x64 ABI: 32-byte shadow space allocated before every call.
    assert!(
        asm.contains("sub rsp, 32"),
        "missing shadow space allocation:\n{}",
        asm
    );

    // Positional argument passing: mix(int, float, int, float, int) passes its 5th
    // argument on the stack ABOVE the shadow space at [rsp + 32].
    assert!(
        asm.contains("mov qword ptr [rsp + 32], r10"),
        "missing positional stack argument store:\n{}",
        asm
    );

    // Variadic snprintf with an f64 argument: bits mirrored into the int register.
    assert!(
        asm.contains("movq r9, xmm3"),
        "missing variadic f64 mirror:\n{}",
        asm
    );

    // --safe v2 on the Windows target: CFF dispatcher + encrypted strings + hidden syms.
    let cfg = ProtectConfig {
        enabled: true,
        seed: Some(42),
    };
    let (asm_safe, _) = qed::compile_to_asm_with_opt(
        &dir.join("main.qed"),
        Target::X86_64Windows,
        VerifyMode::Hybrid,
        false,
        &OptConfig { enabled: true },
        &cfg,
    )
    .unwrap();
    assert!(
        asm_safe.contains("cff_dispatch_"),
        "missing CFF dispatcher in --safe asm"
    );
    assert!(
        asm_safe.contains(".Lqed_estr_buf_"),
        "missing encrypted string buffers"
    );
    assert!(
        asm_safe.contains(".Lfn_"),
        "missing hidden .Lfn_ symbols in --safe asm"
    );
    assert!(
        !asm_safe.contains("\"win64\""),
        "plaintext string leaked in --safe asm"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_selective_and_dot_imports_for_fns_consts_structs_enums_and_generics() {
    let dir = temp_test_dir("selective_imports");
    fs::write(
        dir.join("geo.qed"),
        r#"
const SCALE: int = 10;

enum Axis { X = 1, Y = 2 }

struct Pt {
    x: int;
    y: int;
}

impl Pt {
    fn sum(self) -> int {
        return self.x + self.y;
    }
}

fn pick_first<T>(a: T, b: T) -> T {
    return a;
}
"#,
    )
    .unwrap();

    fs::write(
        dir.join("main.qed"),
        r#"
import std.math { clamp_i, PI };
import std.vec { Vec, new_vec };
import geo { SCALE, Axis, Pt, pick_first };

const DOUBLE_SCALE: int = SCALE * 2;

fn sum_pt(p: *Pt) -> int {
    return p.sum();
}

fn main() -> int {
    let v: *Vec<int> = new_vec<int>();
    v.push(clamp_i(150, 0, 100));
    v.push(DOUBLE_SCALE);
    let p = new Pt { x: pick_first<int>(7, 99), y: (Axis.Y as int) };
    let pi_int = PI as int;
    println(v.get(0), v.get(1), sum_pt(p), pi_int);
    return 0;
}
"#,
    )
    .unwrap();

    let (code, out) = compile_and_run(&dir, "main.qed", BuildOptions::default());
    assert_eq!(code, 0);
    assert_eq!(out, "100 20 9 3\n");

    // The first name in the text, not in a hash map.
    fs::write(dir.join("first.qed"), "import std.math { zeta, PI, alpha, beta, gamma, delta };\nfn main() {}\n").unwrap();
    for _ in 0..20 {
        let err = qed::verify_file(&dir.join("first.qed"), VerifyMode::Hybrid, true).unwrap_err().to_string();
        assert!(err.contains("E0253") && err.contains("'zeta'"), "{err}");
    }

    // Missing selectively imported symbol must fail with E0253
    fs::write(
        dir.join("bad.qed"),
        r#"
import std.math { does_not_exist };
fn main() -> int { return 0; }
"#,
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("bad.qed"), VerifyMode::Hybrid, true)
        .expect_err("missing selective import symbol must fail");
    assert_eq!(err.code, "E0253");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_qed_toml_project_deps_c_helper_and_cli_workflow() {
    let dir = temp_test_dir("pkg_cli_workflow");
    let qedc = env!("CARGO_BIN_EXE_qedc");

    // 1. Test `qedc new demo_app` + `qedc test` + `qedc run`
    let new_out = Command::new(qedc)
        .args(["new", "demo_app"])
        .current_dir(&dir)
        .output()
        .expect("failed to run qedc new");
    assert!(
        new_out.status.success(),
        "qedc new failed: {}",
        String::from_utf8_lossy(&new_out.stderr)
    );
    let demo_dir = dir.join("demo_app");
    assert!(demo_dir.join("qed.toml").exists());
    assert!(demo_dir.join("src/main.qed").exists());

    let test_out = Command::new(qedc)
        .arg("test")
        .current_dir(&demo_dir)
        .output()
        .expect("failed to run qedc test");
    assert!(
        test_out.status.success(),
        "qedc test on scaffolded app failed: {}",
        String::from_utf8_lossy(&test_out.stderr)
    );

    let run_out = Command::new(qedc)
        .arg("run")
        .current_dir(&demo_dir)
        .output()
        .expect("failed to run qedc run");
    assert!(run_out.status.success());
    assert!(
        String::from_utf8_lossy(&run_out.stdout)
            .replace("\r\n", "\n")
            .contains("Hello from demo_app! count=5, first=10")
    );

    // 2. Create a local path dependency `mathkit` with its own `qed.toml` and C helper!
    let lib_dir = dir.join("mathkit");
    fs::create_dir_all(lib_dir.join("src")).unwrap();
    fs::write(
        lib_dir.join("native_mul.c"),
        "long long mk_triple(long long x) { return x * 3; }\n",
    )
    .unwrap();
    fs::write(
        lib_dir.join("qed.toml"),
        r#"
[package]
name = "mathkit"
version = "0.1.0"
entry = "src/lib.qed"

[build]
c_files = ["native_mul.c"]
"#,
    )
    .unwrap();
    fs::write(
        lib_dir.join("src/lib.qed"),
        r#"
extern fn mk_triple(x: int) -> int;

fn triple_plus_one(x: int) -> int {
    return mk_triple(x) + 1;
}
"#,
    )
    .unwrap();
    fs::write(
        lib_dir.join("src/bonus.qed"),
        r#"
const BONUS: int = 100;
"#,
    )
    .unwrap();

    // 3. Create app project using `[dependencies]`, project-root `src/` import, and `-- <args>`
    let app_dir = dir.join("my_app");
    fs::create_dir_all(app_dir.join("src/utils")).unwrap();
    fs::create_dir_all(app_dir.join("src/net")).unwrap();
    fs::write(
        app_dir.join("qed.toml"),
        r#"
[package]
name = "my_app"
version = "0.1.0"
entry = "src/main.qed"

[build]
strict = true

[dependencies]
mathkit = { path = "../mathkit" }
"#,
    )
    .unwrap();
    fs::write(
        app_dir.join("src/utils/num.qed"),
        r#"
fn add_two(x: int) -> int
    ensures result == x + 2
{
    return x + 2;
}
"#,
    )
    .unwrap();
    // Nested module `src/net/worker.qed` imports `utils/num` via `<project_root>/src/`!
    fs::write(
        app_dir.join("src/net/worker.qed"),
        r#"
import utils/num { add_two };
import mathkit { triple_plus_one };
import mathkit.bonus { BONUS };

fn compute(x: int) -> int {
    return triple_plus_one(add_two(x)) + BONUS;
}
"#,
    )
    .unwrap();
    fs::write(
        app_dir.join("src/main.qed"),
        r#"
import net.worker { compute };

fn main(argc: int, argv: *str) -> int {
    let val = compute(10); // triple_plus_one(12) + 100 = 37 + 100 = 137
    if argc >= 3 {
        println(f"{val}:{argv[1]}:{argv[2]}");
    } else {
        println(val);
    }
    return 0;
}
"#,
    )
    .unwrap();

    // Run with forwarded args (`qedc run -- hello world`) from inside a subdirectory (`src/net`)!
    let app_run = Command::new(qedc)
        .args(["run", "--", "hello", "world"])
        .current_dir(app_dir.join("src/net"))
        .output()
        .expect("failed to run qedc run with -- args");
    assert!(
        app_run.status.success(),
        "qedc run failed: {}",
        String::from_utf8_lossy(&app_run.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&app_run.stdout).replace("\r\n", "\n"),
        "137:hello:world\n"
    );

    // Run `qedc build` -> must produce `build/my_app` (or `build/my_app.exe` on Windows) automatically!
    let app_build = Command::new(qedc)
        .arg("build")
        .current_dir(&app_dir)
        .output()
        .expect("failed to run qedc build");
    assert!(
        app_build.status.success(),
        "qedc build failed: {}",
        String::from_utf8_lossy(&app_build.stderr)
    );
    let built_bin = bin_path(&app_dir.join("build"), "my_app");
    assert!(built_bin.exists(), "expected build/my_app to be created");
    let bin_run = Command::new(&built_bin)
        .args(["foo", "bar"])
        .output()
        .expect("failed to execute built binary");
    assert!(bin_run.status.success());
    assert_eq!(
        String::from_utf8_lossy(&bin_run.stdout).replace("\r\n", "\n"),
        "137:foo:bar\n"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_qed_toml_git_dependency_and_lockfile() {
    let dir = temp_test_dir("pkg_git_dep");

    // Create a local git repo to act as a git dependency (works completely offline!)
    let repo_dir = dir.join("tiny_git_lib");
    fs::create_dir_all(repo_dir.join("src")).unwrap();
    fs::write(
        repo_dir.join("src/lib.qed"),
        "fn magic() -> int { return 777; }\n",
    )
    .unwrap();

    let git_init = Command::new("git")
        .args(["init", "--quiet"])
        .current_dir(&repo_dir)
        .status()
        .expect("git must be installed");
    assert!(git_init.success());
    let _ = Command::new("git")
        .args(["config", "user.email", "test@qed.local"])
        .current_dir(&repo_dir)
        .status();
    let _ = Command::new("git")
        .args(["config", "user.name", "QED Test"])
        .current_dir(&repo_dir)
        .status();
    let _ = Command::new("git")
        .args(["add", "."])
        .current_dir(&repo_dir)
        .status();
    let git_commit = Command::new("git")
        .args(["commit", "--quiet", "-m", "initial"])
        .current_dir(&repo_dir)
        .status()
        .unwrap();
    assert!(git_commit.success());

    let app_dir = dir.join("consumer");
    fs::create_dir_all(app_dir.join("src")).unwrap();
    let repo_url = repo_dir.display().to_string().replace('\\', "/");
    fs::write(
        app_dir.join("qed.toml"),
        format!(
            "[package]\nname = \"consumer\"\nentry = \"src/main.qed\"\n\n[dependencies]\ntiny = {{ git = \"{}\" }}\n",
            repo_url
        ),
    )
    .unwrap();
    fs::write(
        app_dir.join("src/main.qed"),
        "import tiny { magic };\nfn main() -> int { println(magic()); return 0; }\n",
    )
    .unwrap();

    let (code, out) = compile_and_run(&app_dir, "src/main.qed", BuildOptions::default());
    assert_eq!(code, 0);
    assert_eq!(out, "777\n");
    assert!(app_dir.join(".qed/deps/tiny").exists());
    assert!(app_dir.join("qed.lock").exists());
    let lock_txt = fs::read_to_string(app_dir.join("qed.lock")).unwrap();
    assert!(lock_txt.contains("[package.tiny]"));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_textbook_strict_binary_search_prefix_sums_vec_and_continue_soundness() {
    let dir = temp_test_dir("strict_prover_upgrades");
    fs::write(
        dir.join("main.qed"),
        r#"
import std.vec { Vec, new_vec };

struct Boxed {
    cap: int;
    items: int[];
}

fn binary_search(arr: int[], target: int) -> int
    ensures result >= -1 && result < arr.len
{
    let lo = 0;
    let hi = arr.len - 1;
    while lo <= hi
        invariant lo >= 0 && hi < arr.len
    {
        let mid = lo + (hi - lo) / 2;
        let v = arr[mid];
        if v == target {
            return mid;
        } else if v < target {
            lo = mid + 1;
        } else {
            hi = mid - 1;
        }
    }
    return -1;
}

fn prefix_sums(arr: int[]) -> int[]
    ensures result.len == arr.len + 1
{
    let ps = make int[arr.len + 1];
    ps[0] = 0;
    for i in 0..arr.len {
        ps[i + 1] = ps[i] + arr[i];
    }
    return ps;
}

fn range_sum(ps: int[], l: int, r: int) -> int
    requires l >= 0 && l <= r && r < ps.len
{
    return ps[r] - ps[l];
}

fn check_struct_field_refinement(b: *Boxed) -> int {
    let cap = b.cap;
    let n = b.items.len;
    prove(n >= 0);
    if cap > 0 {
        prove(cap > 0);
        return cap + n;
    }
    return n;
}

fn main() -> int {
    let data = [2, 5, 8, 12, 16, 23, 38];
    let ps = prefix_sums(data);
    prove(ps.len == 8);
    let rsum = range_sum(ps, 1, 5); // 5 + 8 + 12 + 16 = 41

    // Slice `.len` must survive element writes inside `for i in 0..arr.len`!
    let buf = make int[6];
    for i in 0..buf.len {
        buf[i] = i * 3;
    }
    prove(buf.len == 6);

    // std/vec must be 100% --strict clean!
    let v: *Vec<int> = new_vec<int>();
    v.push(10);
    v.push(20);

    let bx = new Boxed { cap: 7, items: [1, 2, 3] };
    println(
        binary_search(data, 23),
        binary_search(data, 99),
        rsum,
        buf[5],
        v.get(1),
        check_struct_field_refinement(bx)
    );
    return 0;
}
"#,
    )
    .unwrap();

    // Must verify with ZERO runtime checks in --strict mode!
    let report = qed::verify_file(&dir.join("main.qed"), VerifyMode::Strict, true)
        .unwrap_or_else(|e| panic!("strict proof failed:\n{}", e));
    assert_eq!(report.runtime_count(), 0);

    let (code, out) = compile_and_run(
        &dir,
        "main.qed",
        BuildOptions {
            verify_mode: Some(VerifyMode::Strict),
            ..Default::default()
        },
    );
    assert_eq!(code, 0);
    assert_eq!(out, "5 -1 41 15 20 10\n");

    // Soundness: breaking a loop invariant before `continue;` MUST fail with E0403!
    fs::write(
        dir.join("bad_continue.qed"),
        r#"
fn bad_loop(n: int) -> int
    requires n >= 0
{
    let x = 0;
    let i = 0;
    while i < n
        invariant x >= 0
    {
        i += 1;
        if i == 1 {
            x = -5;
            continue;
        }
    }
    return x;
}
fn main() -> int { return bad_loop(3); }
"#,
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("bad_continue.qed"), VerifyMode::Hybrid, true)
        .expect_err("broken invariant on continue must fail with E0403");
    assert_eq!(err.code, "E0403");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_vec_heap_ownership_owned_str_fields_str_null_and_exhaustive_enum_return() {
    let dir = temp_test_dir("llm_ergonomics_mem");
    fs::write(
        dir.join("main.qed"),
        r#"
import std.vec { Vec, new_vec };
import std.str { equals, slice, trim, concat };

enum Level { Low, Mid, High }

struct Token {
    own text: str;
    lvl: Level;
}

fn level_name(l: Level) -> str {
    // Exhaustive enum match MUST satisfy definite-return (no dead fallback return!)
    match l {
        Level.Low => { return "LOW"; }
        Level.Mid => { return "MID"; }
        Level.High => { return "HIGH"; }
    }
}

fn make_token(raw: str, lvl: Level) -> *Token {
    let cleaned = trim(raw);
    return new Token { text: cleaned, lvl: lvl };
}

fn dup_upper_a() -> str {
    let buf = new u8[3];
    buf[0] = 'O' as u8;
    buf[1] = 'K' as u8;
    buf[2] = 0 as u8;
    return buf as str;
}

fn main() -> int {
    // 1. str == null / str != null / let s: str = null
    let empty: str = null;
    assert(empty == null, "null str");
    let lit = "hello";
    assert(lit != null, "non-null str");

    // 2. Pushing heap-owned *Token into Vec<*Token> WITHOUT `move` must NOT UAF!
    let toks: *Vec<*Token> = new_vec<*Token>();
    for i in 0..3 {
        let t = make_token(f"  tok_{i}  ", Level.Mid);
        toks.push(t);
    }
    let t_extra = new Token { text: dup_upper_a(), lvl: Level.High };
    t_extra.text = concat(slice("abcdef", 1, 4), "!");
    toks.push(t_extra);

    let first = toks.get(0);
    let last = toks.get(3);
    println(
        first.text,
        equals(first.text, "tok_0"),
        last.text,
        level_name(last.lvl)
    );
    return 0;
}
"#,
    )
    .unwrap();

    // Run both normal and --safe (heap zeroize catches any premature free immediately!)
    let (c1, out1) = compile_and_run(&dir, "main.qed", BuildOptions::default());
    assert_eq!(c1, 0);
    assert_eq!(out1, "tok_0 true bcd! HIGH\n");

    let (c2, out2) = compile_and_run(
        &dir,
        "main.qed",
        BuildOptions {
            protect: ProtectConfig {
                enabled: true,
                seed: Some(555),
            },
            ..Default::default()
        },
    );
    assert_eq!(c2, 0);
    assert_eq!(out2, "tok_0 true bcd! HIGH\n");

    // An `own str` field gets a copy of a literal, so freeing it is safe.
    fs::write(
        dir.join("own_literal.qed"),
        r#"
struct Tok { own text: str; }
fn main() -> int {
    let t = new Tok { text: "static_lit" };
    println(t.text);
    t.text = "other";
    println(t.text);
    return 0;
}
"#,
    )
    .unwrap();
    let (code, out) = compile_and_run(&dir, "own_literal.qed", BuildOptions::default());
    assert_eq!((code, out.as_str()), (0, "static_lit\nother\n"));

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_short_circuit_guards_and_single_evaluation() {
    let dir = temp_test_dir("short_circuit");
    fs::write(
        dir.join("main.qed"),
        r#"
fn has(a: int[], i: int) -> bool { return i >= 0 && i < a.len && a[i] != 0; }
fn ok(n: int) -> bool { return n == 0 || 100 / n > 1; }
fn hit(p: *int, b: bool) -> bool { p[0] += 1; return b; }
fn main() {
    let a = [42];
    println(has(a,-1), has(a,0), has(a,1), ok(0), ok(2), ok(100));
    println(false && 4/0 == 1, true || 4/0 == 1);
    let p = new int[1];
    let x = hit(p,false) && hit(p,true);
    let y = hit(p,true) || hit(p,false);
    println(x, y, p[0]);
}
"#,
    )
    .unwrap();
    let report = qed::verify_file(&dir.join("main.qed"), VerifyMode::Strict, true).unwrap();
    assert_eq_helper(&report, 0);
    let (code, out) = compile_and_run(&dir, "main.qed", BuildOptions::default());
    assert_eq!(code, 0);
    assert_eq!(out, "false true false true true false\nfalse true\nfalse true 2\n");

    fs::write(
        dir.join("leak.qed"),
        r#"
fn f(n: int) -> int { let ok = n != 0 && 1/n == 0;
return 2/n; }
fn main() {}
"#,
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("leak.qed"), VerifyMode::Strict, true)
        .expect_err("guarded division must not prove a later division");
    assert_eq!(err.code, "E0404");
    assert_eq!(err.span.unwrap().line, 3);

    fs::write(
        dir.join("wrong.qed"),
        "fn f(n: int) -> bool { return n != 0 || 1/n == 0; } fn main() {}\n",
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("wrong.qed"), VerifyMode::Strict, true)
        .expect_err("OR branch must only guard RHS on false LHS");
    assert_eq!(err.code, "E0404");

    fs::write(
        dir.join("type.qed"),
        "fn main() { let x = false && 3; }\n",
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("type.qed"), VerifyMode::Strict, true)
        .expect_err("unreachable RHS must still be type checked");
    assert_eq!(err.code, "E0301");
    let _ = fs::remove_dir_all(&dir);
}

fn assert_eq_helper(report: &qed::prover::report::VerificationReport, runtime: usize) {
    assert_eq!(report.runtime_count(), runtime);
    assert_eq!(report.disproven_count(), 0);
}

#[test]
fn test_wrapping_i64_semantics_and_sound_contracts() {
    let dir = temp_test_dir("wrapping_i64");
    let max = i64::MAX;
    let min = i64::MIN;
    fs::write(
        dir.join("grid.qed"),
        format!(
            r#"
fn main() {{
    let xs = [(-9223372036854775807 - 1), -9223372036854775807, -3, -1, 0, 1, 3, 9223372036854775806, 9223372036854775807];
    for x in xs {{ for y in xs {{ println(x + y, x - y, x * y, -x); }} }}
}}
"#
        ),
    )
    .unwrap();
    let (code, out) = compile_and_run(&dir, "grid.qed", BuildOptions::default());
    assert_eq!(code, 0);
    let points = [min, min + 1, -3, -1, 0, 1, 3, max - 1, max];
    let mut expected = String::new();
    for &x in &points {
        for &y in &points {
            expected.push_str(&format!(
                "{} {} {} {}\n",
                x.wrapping_add(y),
                x.wrapping_sub(y),
                x.wrapping_mul(y),
                x.wrapping_neg()
            ));
        }
    }
    assert_eq!(out, expected);

    fs::write(
        dir.join("inc_bad.qed"),
        "fn inc(x: int) -> int ensures result > x { return x + 1; }\nfn main() {}\n",
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("inc_bad.qed"), VerifyMode::Strict, true)
        .expect_err("overflowing increment contract must not be proven");
    assert_eq!(err.code, "E0401");

    fs::write(
        dir.join("good.qed"),
        r#"
fn inc(x: int) -> int requires x < 9223372036854775807 ensures result > x { return x + 1; }
fn same(x: int) -> int ensures result == x + 1 { return x + 1; }
fn main() { println(inc(9223372036854775806), same(9223372036854775807)); }
"#,
    )
    .unwrap();
    let rep = qed::verify_file(&dir.join("good.qed"), VerifyMode::Strict, true).unwrap();
    assert_eq!(rep.runtime_count(), 0);
    assert_eq!(rep.disproven_count(), 0);
    assert!(rep.obligations.iter().any(|o| o.kind == "ensures"));
    let (code, out) = compile_and_run(&dir, "good.qed", BuildOptions::default());
    assert_eq!(code, 0);
    assert_eq!(out, format!("{} {}\n", max, min));

    fs::write(
        dir.join("bad_prove.qed"),
        "fn main() { prove(9223372036854775807 + 1 > 9223372036854775807); }\n",
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("bad_prove.qed"), VerifyMode::Strict, true)
        .expect_err("wrapping sum cannot be greater than MAX");
    assert_eq!(err.code, "E0400");

    fs::write(
        dir.join("index.qed"),
        "fn main() { let a = [1]; println(a[9223372036854775807 + 1]); }\n",
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("index.qed"), VerifyMode::Strict, true)
        .expect_err("wrapped index is out of bounds");
    assert_eq!(err.code, "E0405");

    // abs_val must reject MIN via its explicit precondition.
    let abs_src = fs::read_to_string("examples/verified/math.qed").unwrap();
    assert!(abs_src.contains("requires x >"));
    fs::write(
        dir.join("abs_min2.qed"),
        format!(
            "{}\nfn main() {{ println(abs_val(-9223372036854775807 - 1)); }}\n",
            abs_src
        ),
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("abs_min2.qed"), VerifyMode::Strict, true)
        .expect_err("abs_val(MIN) must fail precondition/overflow proof");
    assert_eq!(err.code, "E0402");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_vec_bounds_effects_ownership_and_leak_balance() {
    let dir = temp_test_dir("vec_c");
    fs::write(
        dir.join("main.qed"),
        r#"
import std.vec { Vec, new_vec };
struct Tok { own text: str; n: int; }
fn main() {
    let v = new_vec<int>();
    v.push(10);
    v.push(20);
    v.set(1, 30);
    println(v.get(0), v.get(1));
    println(v.pop(), v.len);
    v.clear();
    let all = new_vec<int>();
    for i in 0..1024 { all.push(i); }
    let s = 0;
    for i in 0..1024 { s += all.get(i); }
    println(all.len, s);
    // Repeated growth/clear cycles with owned strings and structs.
    for round in 0..3 {
        let vs = new_vec<str>();
        vs.push("literal");
        for i in 0..40 { vs.push(f"row{i}"); }
        let last = vs.pop();
        vs.set(0, "changed");
        vs.clear();
        let vt = new_vec<*Tok>();
        for i in 0..40 { let t = new Tok { text: f"tok{i}", n: i }; vt.push(t); }
        let one = vt.pop();
        println(last, one.text, vs.len, vt.len);
    }
}
"#,
    )
    .unwrap();
    let rep = qed::verify_file(&dir.join("main.qed"), VerifyMode::Hybrid, true).unwrap();
    assert_eq!(rep.disproven_count(), 0);
    fs::write(
        dir.join("strict.qed"),
        "import std.vec { Vec, new_vec };\nfn main() { let v = new_vec<int>(); v.push(10); v.push(20); v.set(1,30); println(v.get(0),v.get(1)); let x = v.pop(); v.clear(); println(x, v.len); }\n",
    )
    .unwrap();
    let rep_strict = qed::verify_file(&dir.join("strict.qed"), VerifyMode::Strict, true).unwrap();
    assert_eq!(rep_strict.runtime_count(), 0);
    assert_eq!(rep_strict.disproven_count(), 0);
    let (code, out) = compile_and_run(&dir, "main.qed", BuildOptions::default());
    assert_eq!(code, 0);
    let expected = format!(
        "10 30\n30 1\n1024 {}\n{}",
        (0..1024i64).sum::<i64>(),
        "row39 tok39 0 39\n".repeat(3)
    );
    assert_eq!(out, expected);

    // Bounds negatives remain explicit contract failures.
    for (name, body, code) in [
        ("empty_get", "let v = new_vec<int>(); println(v.get(0));", "E0402"),
        ("eq_len", "let v = new_vec<int>(); v.push(3); println(v.get(1));", "E0402"),
        ("neg", "let v = new_vec<int>(); v.push(2); println(v.get(-1));", "E0402"),
        ("set_len", "let v = new_vec<int>(); v.push(1); v.set(1,9);", "E0402"),
        ("empty_pop", "let v = new_vec<int>(); println(v.pop());", "E0402"),
        ("past_pop", "let v = new_vec<int>(); v.push(3); let x = v.pop(); println(v.get(0));", "E0402"),
        ("after_clear", "let v = new_vec<int>(); v.push(42); v.clear(); println(v.get(0));", "E0402"),
    ] {
        let src = format!("import std.vec {{ Vec, new_vec }};\nfn main() {{ {} }}\n", body);
        fs::write(dir.join(format!("{}.qed", name)), src).unwrap();
        let err = qed::verify_file(&dir.join(format!("{}.qed", name)), VerifyMode::Strict, true)
            .expect_err(name);
        assert_eq!(err.code, code, "case {}", name);
    }

    // Borrow invalidation and use-after-move.
    fs::write(
        dir.join("borrow_mut.qed"),
        "import std.vec { Vec, new_vec };\nfn main() { let v = new_vec<str>(); v.push(\"a\"); let t = v.get(0); v.clear(); println(t); }\n",
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("borrow_mut.qed"), VerifyMode::Hybrid, true)
        .expect_err("mutating a container with a live element borrow");
    assert_eq!(err.code, "E0406");
    fs::write(
        dir.join("borrow_move.qed"),
        "import std.vec { Vec, new_vec };\nfn main() { let v = new_vec<str>(); v.push(\"a\"); let t = v.get(0); let u = move v; println(t); }\n",
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("borrow_move.qed"), VerifyMode::Hybrid, true)
        .expect_err("reading borrowed element after moving owner");
    assert_eq!(err.code, "E0406");

    // Capacity calculation overflow traps before allocating. Only std can
    // make a Vec with such a length, so the calculation is called directly.
    fs::write(
        dir.join("cap.qed"),
        r#"
import std.vec { Vec, new_vec };
fn main() {
    let buf = new int[8];
    let v = new Vec<int> { data: buf, len: 4611686018427387904, cap: 4611686018427387904 };
    v.push(1);
}
"#,
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("cap.qed"), VerifyMode::Hybrid, true).expect_err("a Vec made by hand");
    assert_eq!(err.code, "E0313");
    for (name, grow) in [
        ("cap_push", "vec.grown_cap(4611686018427387904, 4611686018427387904, 1);"),
        ("cap_reserve", "let v = new_vec<int>(); v.push(1); v.reserve(4611686018427387904);"),
    ] {
        let file = format!("{name}.qed");
        let source = format!("import std.vec;\nfn main() {{ {grow} println(\"grown\"); }}\n");
        fs::write(dir.join(&file), source).unwrap();
        let rep = qed::verify_file(&dir.join(&file), VerifyMode::Hybrid, true).unwrap();
        assert_eq!(rep.disproven_count(), 0);
        let (code, out) = compile_and_run(&dir, &file, BuildOptions::default());
        assert_ne!(code, 0, "{name}");
        assert!(!out.contains("grown"), "{name}: {out}");
    }

    let bin = bin_path(&dir, "leak_bin");
    qed::compile_to_binary(
        &dir.join("main.qed"),
        &bin,
        &BuildOptions {
            protect: ProtectConfig { enabled: true, seed: Some(7) },
            ..Default::default()
        },
    )
    .unwrap();
    leaks::assert_no_leaks("leaks", &bin);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_for_in_vec_strings_and_mutation_guards() {
    let dir = temp_test_dir("for_in");
    fs::write(
        dir.join("main.qed"),
        r#"
import std.vec { Vec, new_vec };
fn main() {
    for b in "Aя🙂" { let c: u8 = b; println(c as int); }
    let e = new_vec<int>();
    let n = 0;
    for x in e { n += 1; }
    for b in "" { n += 1; }
    println(n);
    let v = new_vec<int>();
    for i in 0..32 { v.push(i); }
    let s = 0;
    for x in v { if x == 1 { continue; } if x == 5 { break; } s += x; }
    println(s, v.len);
    let tmp = new_vec<int>();
    tmp.push(2); tmp.push(3);
    let t = 0;
    for x in tmp { for y in tmp { t += x * y; } }
    println(t);
    let p = new int[1];
    let m = 0;
    for b in make_text(p) { m += 1; }
    println(p[0], m);
}
fn make_text(p: *int) -> str { p[0] += 1; return "a" + "bc"; }
"#,
    )
    .unwrap();
    let (code, out) = compile_and_run(&dir, "main.qed", BuildOptions::default());
    assert_eq!(code, 0);
    assert_eq!(out, "65\n209\n143\n240\n159\n153\n130\n0\n9 32\n25\n1 3\n");

    // For-in over Vec evaluates the source expression once and keeps temporaries alive.
    fs::write(
        dir.join("temp.qed"),
        r#"
import std.vec { Vec, new_vec };
fn mk_vec(p: *int) -> *Vec<int> {
    p[0] += 1;
    let v = new_vec<int>();
    v.push(4); v.push(6);
    return v;
}
fn main() {
    let p = new int[1];
    let s = 0;
    for x in mk_vec(p) { s += x; }
    println(s, p[0]);
}
"#,
    )
    .unwrap();
    let (code, out) = compile_and_run(&dir, "temp.qed", BuildOptions::default());
    assert_eq!(code, 0);
    assert_eq!(out, "10 1\n");

    // strlen is computed once before the string loop, not per iteration.
    fs::write(
        dir.join("strloop.qed"),
        "fn main() { let s = 0; for b in \"Aя🙂\" { s += b as int; } println(s); }\n",
    )
    .unwrap();
    let (asm, _rep) = qed::compile_to_asm_with_opt(
        &dir.join("strloop.qed"),
        Target::host(),
        VerifyMode::Hybrid,
        false,
        &OptConfig { enabled: false, ..Default::default() },
        &ProtectConfig::default(),
    )
    .unwrap();
    assert_eq!(
        asm.matches("strlen").count(),
        1,
        "strlen must be computed once before the byte loop:\n{}",
        asm
    );

    // Mutation, move, alias mutation, and passing to a mutating call are rejected.
    for (name, body, want) in [
        ("mut_push", "for x in v { v.push(x); }", "E0410"),
        ("mut_clear", "let a = v; for x in v { a.clear(); }", "E0410"),
        ("mut_move", "for x in v { let u = move v; }", "E0410"),
        ("mut_call", "for x in v { bump(v); }", "E0410"),
    ] {
        let src = format!(
            "import std.vec {{ Vec, new_vec }};\nfn bump(x: *Vec<int>) {{ x.push(1); }}\nfn main() {{ let v = new_vec<int>(); v.push(1); {} }}\n",
            body
        );
        fs::write(dir.join(format!("{}.qed", name)), src).unwrap();
        let err = qed::verify_file(&dir.join(format!("{}.qed", name)), VerifyMode::Hybrid, true)
            .expect_err(name);
        assert_eq!(err.code, want, "case {}", name);
    }
    fs::write(
        dir.join("fake.qed"),
        "struct Vec { len: int; }\nfn main() { let v = new Vec { len: 2 }; for i in v { println(i); } }\n",
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("fake.qed"), VerifyMode::Hybrid, true)
        .expect_err("user struct Vec must not be treated as std Vec");
    assert_eq!(err.code, "E0301");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_value_structs_copy_return_arrays_nested_and_frame_asm() {
    let dir = temp_test_dir("value_structs");
    fs::write(
        dir.join("main.qed"),
        r#"
struct Pt { x: int; y: int; }
struct Box { pt: Pt; tag: int; }
struct Pair<T> { a: T; b: T; }
struct Big { a: int; b: int; c: bool; d: float; }
fn shifted(p: Pt) -> Pt { p.x += 1; return p; }
fn flip(p: Pt) -> Pt { let t = p.x; p.x = p.y; p.y = t; return p; }
fn build(x: int) -> Big { return Big { a: x, b: x + 1, c: true, d: 2.5 }; }
fn rec(n: int, p: Pt) -> Pt {
    if n <= 0 { return p; }
    p.x += 1;
    return rec(n - 1, p);
}
fn next(p: *int) -> int ensures result >= 0 { let v = p[0]; p[0] += 1; if v < 0 { return 0; } return v; }
fn main() {
    let a = Pt { x: 1, y: 2 };
    let b = shifted(a);
    println(a.x, b.x);
    let c = flip(a);
    println(a.x, c.x, c.y);
    let arr = [a, b];
    arr[0].y = 9;
    println(a.y, arr[0].y, arr[1].x, arr[1].y);
    let inner = Box { pt: a, tag: 77 };
    let copy = inner;
    copy.pt.x = 5;
    println(inner.pt.x, copy.pt.x, copy.tag);
    let p = Pair<int> { a: 7, b: 8 };
    let q = p;
    q.b = 0;
    println(p.b, q.b);
    let d = build(8);
    println(d.a, d.d, d.c, d.b);
    let r = rec(3, a);
    println(r.x, a.x);
    let same = b;
    b = b;
    println(same.x, b.x);
    let side = new int[1];
    side[0] = 0;
    let arr2 = [a, c, b];
    let chosen = arr2[next(side)];
    println(chosen.x, chosen.y, side[0]);
    let hp = new Pt { x: 3, y: 4 };
    let hp2 = hp;
    hp2.x = 99;
    println(hp.x);
}
"#,
    )
    .unwrap();
    let (code, out) = compile_and_run(&dir, "main.qed", BuildOptions::default());
    assert_eq!(code, 0);
    assert_eq!(
        out,
        "1 2\n1 2 1\n2 9 2 2\n1 5 77\n8 0\n8 2.5 true 9\n4 1\n2 2\n1 2 1\n99\n"
    );

    // Nested asm must keep values in the frame, with no heap allocation.
    fs::write(
        dir.join("frame.qed"),
        r#"
struct Pt { x: int; y: int; }
fn build_pt(x: int) -> Pt { return Pt { x: x, y: x + 1 }; }
fn main() { let p = build_pt(3); let q = p; q.x = 9; }
"#,
    )
    .unwrap();
    let (asm, _) = qed::compile_to_asm_with_opt(
        &dir.join("frame.qed"),
        Target::host(),
        VerifyMode::Hybrid,
        false,
        &OptConfig { enabled: false, ..Default::default() },
        &ProtectConfig::default(),
    )
    .unwrap();
    assert!(!asm.contains("_calloc"), "value structs must not heap-allocate:\n{}", asm);
    assert!(!asm.contains("_malloc"), "value structs must not malloc:\n{}", asm);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn allocated_struct_initializers_copy_inline_fields() {
    let output = run_strict_qed(
        "allocated_inline_fields",
        r#"
struct Key { owner: int; slot: int; }
struct Handle { key: Key; }
struct Box { first: Handle; number: int; second: Handle; }
fn handle(n: int) -> Handle { return Handle { key: Key { owner: 7, slot: n } }; }
fn main() {
    let a = handle(23);
    let b = new Box { first: a, number: 42, second: handle(71) };
    a.key.slot = 0;
    println(b.first.key.owner, b.first.key.slot, b.number, b.second.key.owner, b.second.key.slot);
    arena {
        let ar = new Box { first: handle(1), number: 18, second: b.first };
        println(ar.first.key.owner, ar.first.key.slot, ar.number, ar.second.key.owner, ar.second.key.slot);
    }
}
"#,
    );
    assert_eq!(output, "7 23 42 7 71\n7 1 18 7 23\n");
}

#[test]
fn test_option_result_parse_int_try_read_file_and_ownership() {
    let dir = temp_test_dir("sum_types");
    fs::write(
        dir.join("main.qed"),
        r#"
import std.option as opt;
import std.result { Result };
import std.option { Option };
import std.str as s;
import std.fs;

enum My { A(int), B }
enum A { X(int) }
enum B { X(int) }

fn twice(x: int) -> Result<int, int> {
    if x < 0 { return Result.Err(7); }
    return Result.Ok(2 * x);
}

fn show_num(t: str) {
    let r = s.parse_int(t);
    match r {
        Result.Ok(n) => { println(n); }
        Result.Err(e) => { println("bad"); }
    }
}

fn read_res(path: str) {
    let r = fs.try_read_file(path);
    match r {
        Result.Ok(text) => { println(text.len); }
        Result.Err(e) => { println("bad"); }
    }
}

fn main() {
    let o: opt.Option<int> = opt.Option.Some(0);
    match o {
        opt.Option.Some(x) => { println(x); }
        opt.Option.None => { println(-1); }
    }
    let none: Option<int> = Option.None;
    match none { Option.Some(x) => { println(x); } Option.None => { println(-1); } }
    let r = twice(-1);
    match r { Result.Ok(n) => { println(n); } Result.Err(e) => { println(e); } }
    let m: My = My.A(5);
    match m { My.A(x) => { println(x); } My.B => { println(0); } }
    let n: Option<Result<int, int>> = Option.Some(Result.Ok(7));
    match n {
        Option.Some(inner) => {
            match inner { Result.Ok(v) => { println(v); } Result.Err(e) => { println(e); } }
        }
        Option.None => { println("none"); }
    }
    let a: A = A.X(1);
    let b: B = B.X(2);
    let out = 0;
    match a { A.X(v) => { out = v; } }
    match b { B.X(v) => { out += v * 10; } }
    println(out);

    show_num("0"); show_num("-27"); show_num("+1"); show_num("");
    show_num(" 2"); show_num("7x"); show_num("-");
    show_num("9223372036854775807"); show_num("-9223372036854775808");
    show_num("9223372036854775808"); show_num("-9223372036854775809");

    assert(fs.write_file("@@DIR@@/empty.txt", ""));
    read_res("@@DIR@@/empty.txt");
    read_res("@@DIR@@/absent.txt");

    // Match move transfers ownership; using the moved enum is rejected.
    let owned: Result<str, int> = Result.Ok(s.concat("a", "b"));
    match move owned { Result.Ok(text) => { println(text); } Result.Err(e) => { } }
}
"#,
    )
    .unwrap();
    let src_fixed = fs::read_to_string(dir.join("main.qed"))
        .unwrap()
        .replace("@@DIR@@", &escape_qed_string(&dir.to_string_lossy()));
    fs::write(dir.join("main.qed"), src_fixed).unwrap();
    let (code, out) = compile_and_run(&dir, "main.qed", BuildOptions::default());
    assert_eq!(code, 0);
    assert_eq!(
        out,
        "0\n-1\n7\n5\n7\n21\n0\n-27\n1\nbad\nbad\nbad\nbad\n9223372036854775807\n-9223372036854775808\nbad\nbad\n0\nbad\nab\n"
    );

    // Use-after-move on a data enum.
    fs::write(
        dir.join("uam.qed"),
        r#"
import std.result { Result };
import std.str;
fn main() {
    let r: Result<str, int> = Result.Ok(str.concat("a", "b"));
    match move r { Result.Ok(s) => { println(s); } Result.Err(e) => { } }
    match r { Result.Ok(s) => { println(s); } Result.Err(e) => { } }
}
"#,
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("uam.qed"), VerifyMode::Hybrid, true)
        .expect_err("use after match move");
    assert_eq!(err.code, "E0406");

    // Borrowed payload cannot escape its owner.
    fs::write(
        dir.join("escape.qed"),
        r#"
import std.result { Result };
import std.str;
fn mk() -> Result<str, int> { let x = str.concat("a", "b"); return Result.Ok(x); }
fn bad() -> str {
    let r = mk();
    match r { Result.Ok(s) => { return s; } Result.Err(e) => { return ""; } }
}
fn main() {}
"#,
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("escape.qed"), VerifyMode::Hybrid, true)
        .expect_err("borrowed payload escaped");
    assert_eq!(err.code, "E0406");

    // Data-enum integer cast is rejected.
    fs::write(
        dir.join("cast.qed"),
        "import std.option { Option };\nfn main() { let o: Option<int> = Option.Some(1); let x = o as int; }\n",
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("cast.qed"), VerifyMode::Strict, true)
        .expect_err("cast of data enum");
    assert_eq!(err.code, "E0314");

    // Exhaustiveness and scope of payload bindings.
    fs::write(
        dir.join("exh.qed"),
        "import std.option { Option };\nfn main() { let o: Option<int> = Option.Some(1); match o { Option.Some(x) => { println(x); } } }\n",
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("exh.qed"), VerifyMode::Strict, true)
        .expect_err("non-exhaustive data enum match");
    assert_eq!(err.code, "E0319");
    fs::write(
        dir.join("scope.qed"),
        "import std.option { Option };\nfn main() { let o: Option<int> = Option.Some(1); match o { Option.Some(x) => { println(x); } Option.None => { } }\n println(x); }\n",
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("scope.qed"), VerifyMode::Strict, true)
        .expect_err("binding escaped arm");
    assert_eq!(err.code, "E0309");

    // Leak balance for repeated try_read_file Ok/Err/match/drop cycles.
    {
        fs::write(dir.join("leak.qed"), r#"
import std.result { Result };
import std.fs;
fn main() {
    assert(fs.write_file("@@DIR@@/f.txt", "hello"));
    for i in 0..50 {
        let r = fs.try_read_file("@@DIR@@/f.txt");
        match r { Result.Ok(s) => { let l = s.len; } Result.Err(e) => { } }
        let e = fs.try_read_file("@@DIR@@/none.txt");
        match e { Result.Ok(s) => { let l = s.len; } Result.Err(err) => { } }
    }
    assert(fs.write_file("@@DIR@@/empty.txt", ""));
    let z = fs.try_read_file("@@DIR@@/empty.txt");
    match z { Result.Ok(s) => { println(s.len); } Result.Err(e) => { println(-1); } }
}
"#).unwrap();
        let leak_fixed = fs::read_to_string(dir.join("leak.qed"))
            .unwrap()
            .replace("@@DIR@@", &escape_qed_string(&dir.to_string_lossy()));
        fs::write(dir.join("leak.qed"), leak_fixed).unwrap();
        let bin = bin_path(&dir, "leak_bin");
        qed::compile_to_binary(
            &dir.join("leak.qed"),
            &bin,
            &BuildOptions {
                protect: ProtectConfig { enabled: true, seed: Some(9) },
                ..Default::default()
            },
        )
        .unwrap();
        leaks::assert_no_leaks("leaks", &bin);
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_map_set_reference_deterministic_and_ownership_balance() {
    let dir = temp_test_dir("map_set");
    let mut expected_all = String::new();
    for seed in [1i64, 7, 12345] {
        let mut ref_map: std::collections::HashMap<i64, i64> = std::collections::HashMap::new();
        let mut ref_set: std::collections::HashSet<i64> = std::collections::HashSet::new();
        let mut state = seed;
        let mut sum = 0i64;
        let mut sets = 0i64;
        let mut present_count = 0i64;
        for i in 0..10_000i64 {
            state = state.wrapping_mul(1103515245).wrapping_add(12345) & 2147483647;
            let key = (state % 256) - 128;
            let op = (state / 65536) % 4;
            match op {
                0 => { ref_map.insert(key, i); ref_set.insert(key); }
                1 => { ref_map.remove(&key); ref_set.remove(&key); }
                2 => {
                    if let Some(v) = ref_map.get(&key) {
                        sum = sum.wrapping_add(*v + 1);
                        present_count += 1;
                    }
                }
                _ => {
                    if let Some(v) = ref_map.get_mut(&key) {
                        *v = v.wrapping_add(3);
                    }
                    if ref_set.contains(&key) { sets += 1; }
                }
            }
        }
        expected_all.push_str(&format!(
            "{} {} {} {} {} {}\n",
            seed,
            ref_map.len(),
            sum,
            present_count,
            ref_set.len(),
            sets
        ));
    }
    let qed_src = format!(
        r#"
import std.map {{ Map, new_map }};
import std.set {{ Set, new_set }};
import std.option {{ Option }};
fn run(seed: int) {{
    let m = new_map<int, int>();
    let s = new_set<int>();
    let state = seed;
    let sum = 0;
    let pc = 0;
    let sc = 0;
    for i in 0..10000 {{
        state = (state * 1103515245 + 12345) & 2147483647;
        let key = (state % 256) - 128;
        let op = (state / 65536) % 4;
        if op == 0 {{
            m.insert(key, i);
            s.insert(key);
        }} else if op == 1 {{
            m.remove(key);
            s.remove(key);
        }} else if op == 2 {{
            let o = m.get(key);
            match o {{
                Option.Some(v) => {{ sum += v + 1; pc += 1; }}
                Option.None => {{ }}
            }}
        }} else {{
            if m.contains(key) {{
                let o = m.get(key);
                match o {{
                    Option.Some(v) => {{ m.insert(key, v + 3); }}
                    Option.None => {{ }}
                }}
            }}
            if s.contains(key) {{ sc += 1; }}
        }}
    }}
    println(seed, m.len, sum, pc, s.len, sc);
}}
fn main() {{ run(1); run(7); run(12345); }}
"#
    );
    fs::write(dir.join("ref.qed"), qed_src).unwrap();
    let (code, out) = compile_and_run(&dir, "ref.qed", BuildOptions::default());
    assert_eq!(code, 0);
    assert_eq!(out, expected_all);

    // Collision chain (keys share initial slot for power-of-two capacity) + edge keys.
    fs::write(
        dir.join("collide.qed"),
        r#"
import std.map { Map, new_map };
import std.set { Set, new_set };
import std.option { Option };
import std.str;
fn main() {
    let m = new_map<int, int>();
    for i in 0..32 { m.insert(i * 8, i); }
    for i in 0..32 { if i % 3 == 0 { m.remove(i * 8); } }
    for i in 0..32 { if i % 3 == 0 { m.insert(i * 8, i + 100); } }
    let total = 0;
    for i in 0..32 {
        let o = m.get(i * 8);
        match o { Option.Some(v) => { total += v; } Option.None => { total += 1000; } }
    }
    m.insert(-9223372036854775807 - 1, 9);
    let mn = m.get(-9223372036854775807 - 1);
    let mnv = 0;
    match mn { Option.Some(v) => { mnv = v; } Option.None => { } }
    let ms = new_map<str, int>();
    let a = str.concat("ke", "y");
    let b = str.concat("k", "ey");
    ms.insert(a, 42);
    let hit = ms.get(b);
    let hv = 0;
    match hit { Option.Some(v) => { hv = v; } Option.None => { } }
    m.clear();
    let s = new_set<int>();
    for i in 0..16 { s.insert(i * 8); }
    for i in 0..16 { s.remove(i * 8); }
    println(total, m.len, mnv, hv, s.len, s.contains(0));
}
"#,
    )
    .unwrap();
    let (code, out) = compile_and_run(&dir, "collide.qed", BuildOptions::default());
    assert_eq!(code, 0);
    // expected total computed with the same rule
    let mut refm: std::collections::HashMap<i64, i64> = std::collections::HashMap::new();
    for i in 0..32i64 { refm.insert(i * 8, i); }
    for i in 0..32i64 { if i % 3 == 0 { refm.remove(&(i * 8)); } }
    for i in 0..32i64 { if i % 3 == 0 { refm.insert(i * 8, i + 100); } }
    let total: i64 = (0..32i64).map(|i| *refm.get(&(i * 8)).unwrap_or(&1000)).sum();
    assert_eq!(out, format!("{} 0 9 42 0 false\n", total));

    // Empty string key, UTF-8 content equality, and independent value copies.
    fs::write(
        dir.join("strings.qed"),
        r#"
import std.map { Map, new_map };
import std.set { Set, new_set };
import std.option { Option };
import std.str;
struct Val { x: int; y: int; }
fn main() {
    let ms = new_map<str, str>();
    ms.insert("", "empty");
    ms.insert("я🙂", "utf");
    let copy = ms.get("я🙂");
    ms.clear();
    match copy { Option.Some(v) => { println(v, ms.len, ms.contains("")); } Option.None => { println("missing"); } }
    let mv = new_map<int, Val>();
    mv.insert(1, Val { x: 3, y: 4 });
    let ov = mv.get(1);
    mv.clear();
    match ov { Option.Some(p) => { println(p.x, p.y); } Option.None => { println(-1); } }
    let st = new_set<str>();
    st.insert("same");
    let t = str.concat("sa", "me");
    println(st.contains(t), st.len);
}
"#,
    )
    .unwrap();
    let (code, out) = compile_and_run(&dir, "strings.qed", BuildOptions::default());
    assert_eq!(code, 0);
    assert_eq!(out, "utf 0 false\n3 4\ntrue 1\n");

    // Leak balance with repeated growth/remove/clear/drop of string maps and sets.
    {
        fs::write(dir.join("leak.qed"), r#"
import std.map { Map, new_map };
import std.set { Set, new_set };
import std.option { Option };
fn main() {
    for round in 0..4 {
        let m = new_map<str, str>();
        for i in 0..80 { m.insert(f"k{i}", f"v{i}"); }
        m.insert("k3", f"new{3}");
        m.insert("k3", f"new{4}");
        for i in 0..40 { m.remove(f"k{i}"); }
        let o = m.get("k60");
        match o { Option.Some(v) => { let l = v.len; } Option.None => { } }
        let s = new_set<str>();
        for i in 0..80 { s.insert(f"s{i}"); }
        s.remove("s1");
        s.contains("s2");
    }
}
"#).unwrap();
        let bin = bin_path(&dir, "leak_bin");
        qed::compile_to_binary(
            &dir.join("leak.qed"),
            &bin,
            &BuildOptions {
                protect: ProtectConfig { enabled: true, seed: Some(11) },
                ..Default::default()
            },
        )
        .unwrap();
        leaks::assert_no_leaks("leaks", &bin);
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_function_values_modules_callbacks_and_indirect_asm() {
    let dir = temp_test_dir("fn_values");
    fs::write(
        dir.join("helper.qed"),
        r#"
fn inc(x: int) -> int { return x + 1; }
fn dec(x: int) -> int { return x - 1; }
fn even(x: int) -> bool { return x % 2 == 0; }
fn bump(p: *int, d: int) -> int { p[0] += d; return p[0]; }
fn fsum(a: int, b: float, c: int, d: float, e: int, f: float, g: int) -> float {
    return (a + c + e + g) as float + b + d + f;
}
fn fx(x: float) -> float { return x * 2.0; }
"#,
    )
    .unwrap();
    fs::write(
        dir.join("main.qed"),
        r#"
import helper;
import helper { inc, dec };
fn pick(b: bool) -> fn(int) -> int {
    if b { return inc; }
    return dec;
}
fn apply(p: fn(int) -> int, x: int) -> int { return p(x); }
fn count(a: int[], p: fn(int) -> bool) -> int {
    let n = 0;
    for i in a { if p(i) { n += 1; } }
    return n;
}
struct Handler { f: fn(int) -> bool; }
fn main() {
    let pred = helper.even;
    println(pred(10), pred(7), apply(helper.dec, 8));
    println(count([1, 2, 3, 4, 5], helper.even));
    let f1 = helper.inc;
    let f2 = dec;
    println(f1(9), f2(9));
    let p = pick(true);
    let q = pick(false);
    println(p(4), q(4), pick(true)(11), pick(false)(11));
    let side = new int[1];
    let eff: fn(*int, int) -> int = helper.bump;
    println(eff(side, 3), side[0]);
    let mixed: fn(int, float, int, float, int, float, int) -> float = helper.fsum;
    println(mixed(1, 2.5, 3, 4.25, 5, 0.25, 7));
    let rf: fn(float) -> float = helper.fx;
    println(rf(1.5));
    let h = new Handler { f: helper.even };
    println(h.f(2), h.f(3));
    let f = helper.inc;
    f = helper.dec;
    println(f(20));
    let even = helper.dec;
    println(even(20), helper.even(20));
}
"#,
    )
    .unwrap();
    let (code, out) = compile_and_run(&dir, "main.qed", BuildOptions::default());
    assert_eq!(code, 0);
    assert_eq!(
        out,
        "true false 7\n2\n10 8\n5 3 12 10\n3 3\n23\n3\ntrue false\n19\n19 true\n"
    );

    // Indirect call in generated assembly when the target is not statically known.
    fs::write(
        dir.join("ind.qed"),
        r#"
fn up(x: int) -> int { return x + 1; }
fn down(x: int) -> int { return x - 1; }
fn pick(b: bool) -> fn(int) -> int { if b { return up; } return down; }
fn main() { let p = pick(true); println(p(41)); }
"#,
    )
    .unwrap();
    let (asm, _) = qed::compile_to_asm_with_opt(
        &dir.join("ind.qed"),
        Target::host(),
        VerifyMode::Hybrid,
        false,
        &OptConfig { enabled: false, ..Default::default() },
        &ProtectConfig::default(),
    )
    .unwrap();
    assert!(
        asm.contains("blr") || asm.contains("call rax"),
        "expected a real indirect call instruction in asm:\n{}",
        asm
    );

    // Negative cases: arity, signature, null, contracts, inferred consuming params.
    for (name, src, code) in [
        (
            "arity.qed",
            "fn even(x: int) -> bool { return x % 2 == 0; }\nfn main() { let p = even; println(p(2,3)); }\n",
            "E0318",
        ),
        (
            "sig.qed",
            "fn even(x: int) -> bool { return x % 2 == 0; }\nfn main() { let p: fn(int) -> int = even; }\n",
            "E0301",
        ),
        (
            "null.qed",
            "fn main() { let p: fn(int) -> bool = null; }\n",
            "E0301",
        ),
        (
            "contract.qed",
            "fn pos(n: int) -> int requires n > 0 { return n; }\nfn main() { let f: fn(int) -> int = pos; }\n",
            "E0402",
        ),
        (
            "own.qed",
            "fn take(own a: int[]) -> int { return a.len; }\nfn main() { let f: fn(int[]) -> int = take; }\n",
            "E0301",
        ),
        (
            "effect_consume.qed",
            "fn eat(a: int[]) { free(a); }\nfn main() { let f: fn(int[]) -> void = eat; }\n",
            "E0301",
        ),
    ] {
        fs::write(dir.join(name), src).unwrap();
        let err = qed::verify_file(&dir.join(name), VerifyMode::Hybrid, true)
            .expect_err(name);
        assert_eq!(err.code, code, "case {}", name);
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_end_to_end_stats_utility_with_maps_sets_functions_and_files() {
    let dir = temp_test_dir("e2e_stats");
    fs::write(
        dir.join("main.qed"),
        r#"
import std.result { Result };
import std.fs;
import std.str as s;
import std.vec { Vec, new_vec };
import std.map { Map, new_map };
import std.set { Set, new_set };
import std.option { Option };

struct Stats {
    numbers: int;
    errors: int;
    evens: int;
    distinct: int;
    two_count: int;
}

fn is_even(x: int) -> bool { return x % 2 == 0; }

fn count_matching(xs: *Vec<int>, pred: fn(int) -> bool) -> int {
    let n = 0;
    for x in xs { if pred(x) { n += 1; } }
    return n;
}

fn analyze(path: str) -> Stats {
    let nums = new_vec<int>();
    let errors = 0;
    let content = fs.try_read_file(path);
    match content {
        Result.Ok(text) => {
            let bytes = text as *u8;
            let n = s.len(text);
            let start = 0;
            for i in 0..n {
                if bytes[i] == ('\n' as u8) || i + 1 == n {
                    let end = i;
                    if end > start {
                        let line = s.slice(text, start, end);
                        let parsed = s.parse_int(line);
                        match parsed {
                            Result.Ok(v) => { nums.push(v); }
                            Result.Err(e) => { errors += 1; }
                        }
                    }
                    start = i + 1;
                }
            }
        }
        Result.Err(e) => { return Stats { numbers: -1, errors: -1, evens: 0, distinct: 0, two_count: 0 }; }
    }
    let counts = new_map<int, int>();
    let seen = new_set<int>();
    let evens = 0;
    for x in nums {
        let o = counts.get(x);
        match o {
            Option.Some(c) => { counts.insert(x, c + 1); }
            Option.None => { counts.insert(x, 1); }
        }
        seen.insert(x);
    }
    evens = count_matching(nums, is_even);
    let two = 0;
    let q = counts.get(2);
    match q { Option.Some(c) => { two = c; } Option.None => { two = 0; } }
    return Stats {
        numbers: nums.len,
        errors: errors,
        evens: evens,
        distinct: seen.len,
        two_count: two
    };
}

fn main() {
    let st = analyze("@@DIR@@/numbers.txt");
    println(st.numbers, st.errors, st.evens, st.distinct, st.two_count);
    let empty = analyze("@@DIR@@/empty.txt");
    println(empty.numbers, empty.errors);
    let missing = analyze("@@DIR@@/missing.txt");
    println(missing.numbers);
}
"#.replace("@@DIR@@", &escape_qed_string(&dir.to_string_lossy())),
    )
    .unwrap();
    fs::write(dir.join("numbers.txt"), "2\n3\n2\nbad\n4\n").unwrap();
    fs::write(dir.join("empty.txt"), "").unwrap();
    let (code, out) = compile_and_run(&dir, "main.qed", BuildOptions::default());
    assert_eq!(code, 0);
    assert_eq!(out, "4 1 3 3 2\n0 0\n-1\n");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_for_in_and_value_struct_leak_balance() {
    let dir = temp_test_dir("de_leaks");
    fs::write(
        dir.join("d.qed"),
        r#"
import std.vec { Vec, new_vec };
fn main() {
    for round in 0..10 {
        let v = new_vec<str>();
        for i in 0..40 { v.push(f"row{i}"); }
        let n = 0;
        let total = 0;
        for x in v { n += 1; }
        for b in f"tmp{round}" { total += b as int; }
        let tmp = new_vec<int>();
        for i in 0..32 { tmp.push(i); }
        let s = 0;
        for x in tmp { s += x; }
        for y in tmp { for z in tmp { s += y - z; } }
    }
}
"#,
    )
    .unwrap();
    let (code, _out) = compile_and_run(&dir, "d.qed", BuildOptions::default());
    assert_eq!(code, 0);
    fs::write(
        dir.join("e.qed"),
        r#"
struct Pt { x: int; y: int; }
struct Box { pt: Pt; tag: int; }
fn flip(p: Pt) -> Pt { let t = p.x; p.x = p.y; p.y = t; return p; }
fn main() {
    for round in 0..100 {
        let a = Pt { x: round, y: round + 1 };
        let b = flip(a);
        let arr = [a, b];
        arr[0].y = round + 2;
        let bx = Box { pt: arr[0], tag: round };
        let cp = bx;
        cp.pt.x = -round;
    }
}
"#,
    )
    .unwrap();
    let (code, _out) = compile_and_run(&dir, "e.qed", BuildOptions::default());
    assert_eq!(code, 0);
    for name in ["d.qed", "e.qed"] {
        let bin = bin_path(&dir, &format!("leak_{}", name.replace('.', "_")));
        qed::compile_to_binary(
            &dir.join(name),
            &bin,
            &BuildOptions {
                protect: ProtectConfig { enabled: true, seed: Some(13) },
                ..Default::default()
            },
        )
        .unwrap();
        leaks::assert_no_leaks(name, &bin);
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_short_circuit_reachable_unknown_rhs_stays_unknown() {
    let dir = temp_test_dir("recheck_a");
    let programs = [
        (
            "and_false.qed",
            r#"
fn main() {
    let a = [false];
    prove(true && a[0]);
    println(true && a[0]);
}
"#,
        ),
        (
            "or_not_false.qed",
            r#"
fn main() {
    let a = [true];
    prove(!(false || a[0]));
    println(!(false || a[0]));
}
"#,
        ),
    ];
    for (name, src) in programs {
        fs::write(dir.join(name), src).unwrap();
        let err = qed::verify_file(&dir.join(name), VerifyMode::Strict, true)
            .expect_err("unknown reachable RHS must not be treated as neutral");
        assert_eq!(err.code, "E0400", "case {}: {:?}", name, err);
        assert_eq_span_line(&err, 4);
        // Hybrid must emit a real runtime check, not a proof.
        let rep = qed::verify_file(&dir.join(name), VerifyMode::Hybrid, true).unwrap();
        assert!(rep.runtime_count() >= 1, "case {}: {:?}", name, rep.obligations);
        assert_eq!(rep.disproven_count(), 0);
        let (code, out, err) = compile_and_watch(&dir, name, BuildOptions::default());
        assert_ne!(code, 0, "case {} should trap before printing", name);
        assert!(!out.contains("RUNTIME") && err.contains("RUNTIME CONTRACT VIOLATION"), "case {} output: {:?}", name, err);
        assert!(!out.contains("\nfalse\n"), "case {} printed after failed prove: {:?}", name, out);
    }

    // True array element is still unknown to the prover in strict mode, but the
    // Hybrid runtime check passes and the real value is printed.
    fs::write(
        dir.join("and_true.qed"),
        "fn main() { let a = [true]; prove(true && a[0]); println(true && a[0]); }\n",
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("and_true.qed"), VerifyMode::Strict, true)
        .expect_err("array element remains abstract in strict mode");
    assert_eq!(err.code, "E0400");
    let (code, out) = compile_and_run(&dir, "and_true.qed", BuildOptions::default());
    assert_eq!(code, 0);
    assert_eq!(out, "true\n");

    // Nested negation and runtime calls in the reachable RHS.
    fs::write(
        dir.join("call_rhs.qed"),
        r#"
fn side(p: *int) -> bool {
    return p[0] > 0;
}
fn main() {
    let p = new int[1];
    prove(true && side(p));
    println(p[0] + 1);
}
"#,
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("call_rhs.qed"), VerifyMode::Strict, true)
        .expect_err("call in reachable RHS is unknown");
    assert_eq!(err.code, "E0400");
    let rep = qed::verify_file(&dir.join("call_rhs.qed"), VerifyMode::Hybrid, true).unwrap();
    assert!(rep.runtime_count() >= 1);
    let (code, out, err) = compile_and_watch(&dir, "call_rhs.qed", BuildOptions::default());
    assert_ne!(code, 0);
    assert!(!out.contains("RUNTIME") && err.contains("RUNTIME CONTRACT VIOLATION"), "trap output: {:?}", err);
    assert!(!out.contains("\n1\n"), "println must not execute after failed runtime prove: {:?}", out);

    fs::write(
        dir.join("nested_true.qed"),
        r#"
fn main() {
    let a = [true];
    println(!(false || a[0]), false || a[0]);
}
"#,
    )
    .unwrap();
    let (code, out) = compile_and_run(&dir, "nested_true.qed", BuildOptions::default());
    assert_eq!(code, 0);
    assert_eq!(out, "false true\n");

    // Pure contract expressions must also keep reachable RHS uncertainty.
    fs::write(
        dir.join("pure_contract.qed"),
        r#"
fn f(a: int[]) -> int requires true && a[0] > 0 { return 0; }
fn main() { let a = [1]; println(f(a)); }
"#,
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("pure_contract.qed"), VerifyMode::Strict, true)
        .expect_err("unknown pure contract condition must fail strict");
    assert_eq!(err.code, "E0402");
    let _ = fs::remove_dir_all(&dir);
}

fn assert_eq_span_line(err: &qed::diagnostics::CompileError, line: usize) {
    assert_eq!(err.span.map(|s| s.line), Some(line), "span: {:?}", err.span);
}

#[test]
fn test_pointer_param_aliasing_soundness_and_precision() {
    let dir = temp_test_dir("alias_params");

    // 1. Direct field writes through two formal parameters that may alias.
    fs::write(
        dir.join("cell_alias.qed"),
        "struct Cell { n: int; }\nfn check_pair(a: *Cell, b: *Cell) {\n    a.n = 10;\n    b.n = 20;\n    prove(a.n == 10);\n    println(a.n);\n}\nfn main() {\n    let c = new Cell { n: 0 };\n    check_pair(c,c);\n}\n",
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("cell_alias.qed"), VerifyMode::Strict, true)
        .expect_err("prove(a.n == 10) must not be proven when a and b may alias");
    assert_eq!(err.code, "E0400", "cell_alias: {:?}", err);
    assert_eq_span_line(&err, 5);
    let rep = qed::verify_file(&dir.join("cell_alias.qed"), VerifyMode::Hybrid, true).unwrap();
    assert_eq!(rep.disproven_count(), 0, "alias loss must not fabricate a model: {:?}", rep.obligations);
    assert!(rep.runtime_count() >= 1, "expected runtime prove check: {:?}", rep.obligations);
    let (code, out, err) = compile_and_watch(&dir, "cell_alias.qed", BuildOptions::default());
    assert_ne!(code, 0);
    assert!(!out.contains("RUNTIME") && err.contains("RUNTIME CONTRACT VIOLATION"), "output: {:?}", err);
    assert!(!out.contains("\n20\n"), "println after failed prove: {:?}", out);

    // 2. Vec mutation through aliased parameters: get(0) is invalid after b.clear().
    fs::write(
        dir.join("vec_alias.qed"),
        "import std.vec { Vec, new_vec };\nfn check_pair(a: *Vec<int>, b: *Vec<int>) {\n    a.clear();\n    a.push(7);\n    b.clear();\n    println(a.len,a.get(0));\n}\nfn main() {\n    let v = new_vec<int>();\n    check_pair(v,v);\n}\n",
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("vec_alias.qed"), VerifyMode::Strict, true)
        .expect_err("get(0) precondition must not be proven after clearing a possible alias");
    assert_eq!(err.code, "E0402", "vec_alias: {:?}", err);
    assert_eq_span_line(&err, 6);
    let rep = qed::verify_file(&dir.join("vec_alias.qed"), VerifyMode::Hybrid, true).unwrap();
    assert_eq!(rep.disproven_count(), 0, "alias loss must not fabricate a model: {:?}", rep.obligations);
    assert!(rep.runtime_count() >= 1, "expected runtime precondition check: {:?}", rep.obligations);
    let (code, out, err) = compile_and_watch(&dir, "vec_alias.qed", BuildOptions::default());
    assert_ne!(code, 0);
    assert!(!out.contains("RUNTIME") && err.contains("RUNTIME CONTRACT VIOLATION"), "output: {:?}", err);
    assert!(!out.contains("0 7"), "println after invalid get: {:?}", out);

    // 3. Mutation through a third-party function invalidates possible aliases.
    fs::write(
        dir.join("third_party.qed"),
        "struct Cell { n: int; }\nfn mutate(p: *Cell) { p.n = 9; }\nfn caller(a: *Cell, b: *Cell) {\n    a.n = 1;\n    mutate(b);\n    prove(a.n == 1);\n}\nfn main() {\n    let c = new Cell { n: 0 };\n    caller(c,c);\n}\n",
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("third_party.qed"), VerifyMode::Strict, true)
        .expect_err("mutation through b must invalidate a's field on possible alias");
    assert_eq!(err.code, "E0400", "third_party: {:?}", err);
    assert_eq_span_line(&err, 6);
    let rep = qed::verify_file(&dir.join("third_party.qed"), VerifyMode::Hybrid, true).unwrap();
    assert_eq!(rep.disproven_count(), 0);
    assert!(rep.runtime_count() >= 1);
    let (code, out, err) = compile_and_watch(&dir, "third_party.qed", BuildOptions::default());
    assert_ne!(code, 0);
    assert!(!out.contains("RUNTIME") && err.contains("RUNTIME CONTRACT VIOLATION"), "output: {:?}", err);

    // 4. Alias introduced through let.
    fs::write(
        dir.join("let_alias.qed"),
        "struct Cell { n: int; }\nfn aliased(a: *Cell, b: *Cell) {\n    let p = b;\n    a.n = 10;\n    p.n = 20;\n    prove(a.n == 10);\n}\nfn main() {\n    let c = new Cell { n: 0 };\n    aliased(c,c);\n}\n",
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("let_alias.qed"), VerifyMode::Strict, true)
        .expect_err("local let alias must be treated as possible alias");
    assert_eq!(err.code, "E0400", "let_alias: {:?}", err);
    assert_eq_span_line(&err, 6);
    let rep = qed::verify_file(&dir.join("let_alias.qed"), VerifyMode::Hybrid, true).unwrap();
    assert_eq!(rep.disproven_count(), 0);
    assert!(rep.runtime_count() >= 1);
    let (code, out, err) = compile_and_watch(&dir, "let_alias.qed", BuildOptions::default());
    assert_ne!(code, 0);
    assert!(!out.contains("RUNTIME") && err.contains("RUNTIME CONTRACT VIOLATION"), "output: {:?}", err);

    // 5. Alias through a pointer stored in a struct field.
    fs::write(
        dir.join("field_alias.qed"),
        "struct Cell { n: int; }\nstruct Holder { p: *Cell; }\nfn touch(h: *Holder, b: *Cell) {\n    b.n = 0;\n    h.p.n = 7;\n    prove(b.n == 0);\n}\nfn main() {\n    let h = new Holder { p: new Cell { n: 0 } };\n    touch(h, h.p);\n}\n",
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("field_alias.qed"), VerifyMode::Strict, true)
        .expect_err("field pointer may alias parameter b");
    assert_eq!(err.code, "E0400", "field_alias: {:?}", err);
    assert_eq_span_line(&err, 6);
    let rep = qed::verify_file(&dir.join("field_alias.qed"), VerifyMode::Hybrid, true).unwrap();
    assert_eq!(rep.disproven_count(), 0);
    assert!(rep.runtime_count() >= 1);
    let (code, out, err) = compile_and_watch(&dir, "field_alias.qed", BuildOptions::default());
    assert_ne!(code, 0);
    assert!(!out.contains("RUNTIME") && err.contains("RUNTIME CONTRACT VIOLATION"), "output: {:?}", err);

    // 6. Indirect call may mutate any reachable struct object.
    fs::write(
        dir.join("indirect_alias.qed"),
        "struct Cell { n: int; }\nfn set(p: *Cell) { p.n = 9; }\nfn caller(a: *Cell, b: *Cell) {\n    a.n = 1;\n    let g: fn(*Cell) -> void = set;\n    g(b);\n    prove(a.n == 1);\n}\nfn main() {\n    let c = new Cell { n: 0 };\n    caller(c,c);\n}\n",
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("indirect_alias.qed"), VerifyMode::Strict, true)
        .expect_err("indirect call must invalidate aliased field facts");
    assert_eq!(err.code, "E0400", "indirect_alias: {:?}", err);
    assert_eq_span_line(&err, 7);
    let rep = qed::verify_file(&dir.join("indirect_alias.qed"), VerifyMode::Hybrid, true).unwrap();
    assert_eq!(rep.disproven_count(), 0);
    assert!(rep.runtime_count() >= 1);
    let (code, out, err) = compile_and_watch(&dir, "indirect_alias.qed", BuildOptions::default());
    assert_ne!(code, 0);
    assert!(!out.contains("RUNTIME") && err.contains("RUNTIME CONTRACT VIOLATION"), "output: {:?}", err);

    // 7. Wrapper chain longer than the old five-iteration summary fixed point:
    // distinct objects must retain precise field effects through all wrappers.
    fs::write(
        dir.join("wrappers.qed"),
        "struct Cell { n: int; }\nfn w7(a: *Cell, b: *Cell) { a.n = 1; b.n = 2; }\nfn w6(a: *Cell, b: *Cell) { w7(a,b); }\nfn w5(a: *Cell, b: *Cell) { w6(a,b); }\nfn w4(a: *Cell, b: *Cell) { w5(a,b); }\nfn w3(a: *Cell, b: *Cell) { w4(a,b); }\nfn w2(a: *Cell, b: *Cell) { w3(a,b); }\nfn w1(a: *Cell, b: *Cell) { w2(a,b); }\nfn main() {\n    let x = new Cell { n: 0 };\n    let y = new Cell { n: 0 };\n    w1(x,y);\n    prove(x.n == 1);\n    prove(y.n == 2);\n    println(x.n, y.n);\n}\n",
    )
    .unwrap();
    let rep = qed::verify_file(&dir.join("wrappers.qed"), VerifyMode::Strict, true)
        .unwrap_or_else(|e| panic!("distinct wrapper chain must stay proven: {}", e));
    assert_eq!(rep.runtime_count(), 0, "wrapper chain lost precision: {:?}", rep.obligations);
    assert_eq!(rep.disproven_count(), 0);
    let (code, out) = compile_and_run(
        &dir,
        "wrappers.qed",
        BuildOptions { verify_mode: Some(VerifyMode::Strict), ..Default::default() },
    );
    assert_eq!(code, 0);
    assert_eq!(out, "1 2\n");

    // 8. Positive: two independent `new` objects remain distinct and precise.
    fs::write(
        dir.join("two_new.qed"),
        "struct Cell { n: int; }\nfn main() {\n    let a = new Cell { n: 0 };\n    let b = new Cell { n: 0 };\n    a.n = 10;\n    b.n = 20;\n    prove(a.n == 10);\n    prove(b.n == 20);\n    println(a.n, b.n);\n}\n",
    )
    .unwrap();
    let rep = qed::verify_file(&dir.join("two_new.qed"), VerifyMode::Strict, true).unwrap();
    assert_eq!(rep.runtime_count(), 0);
    assert_eq!(rep.disproven_count(), 0);
    let (code, out) = compile_and_run(
        &dir,
        "two_new.qed",
        BuildOptions { verify_mode: Some(VerifyMode::Strict), ..Default::default() },
    );
    assert_eq!(code, 0);
    assert_eq!(out, "10 20\n");

    // 9. Positive: push/get precision on one vector must survive alias-aware summaries.
    fs::write(
        dir.join("one_vec.qed"),
        "import std.vec { Vec, new_vec };\nfn main() {\n    let v = new_vec<int>();\n    v.push(7);\n    prove(v.len == 1);\n    println(v.get(0));\n}\n",
    )
    .unwrap();
    let rep = qed::verify_file(&dir.join("one_vec.qed"), VerifyMode::Strict, true).unwrap();
    assert_eq!(rep.runtime_count(), 0);
    assert_eq!(rep.disproven_count(), 0);
    let (code, out) = compile_and_run(
        &dir,
        "one_vec.qed",
        BuildOptions { verify_mode: Some(VerifyMode::Strict), ..Default::default() },
    );
    assert_eq!(code, 0);
    assert_eq!(out, "7\n");

    let _ = fs::remove_dir_all(&dir);
}

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[test]
fn test_arm64_value_struct_field_fast_paths_all_modes() {
    let dir = temp_test_dir("arm64_vs_fields");
    let modes: Vec<(&str, BuildOptions)> = vec![
        ("opt", BuildOptions::default()),
        (
            "no-opt",
            BuildOptions {
                opt: OptConfig { enabled: false },
                ..Default::default()
            },
        ),
        (
            "safe",
            BuildOptions {
                protect: ProtectConfig {
                    enabled: true,
                    seed: Some(1337),
                },
                ..Default::default()
            },
        ),
        (
            "safe-noopt",
            BuildOptions {
                opt: OptConfig { enabled: false },
                protect: ProtectConfig {
                    enabled: true,
                    seed: Some(42),
                },
                ..Default::default()
            },
        ),
    ];

    fs::write(
        dir.join("seven.qed"),
        "struct Pt { x: int; y: int; }\nfn main() {\n    let p = Pt { x: 3, y: 4 };\n    println(p.x + p.y);\n}\n",
    )
    .unwrap();
    fs::write(
        dir.join("eighteen.qed"),
        "struct Pt { x: int; y: int; }\nfn sum(a: Pt[]) -> int {\n    let s = 0;\n    for p in a { s += p.x + p.y; }\n    return s;\n}\nfn main() { let a = [Pt { x: 3,y: 4 },Pt { x: 5,y: 6 }]; println(sum(a)); }\n",
    )
    .unwrap();
    for (mode_name, opts) in &modes {
        let (code, out) = compile_and_run(&dir, "seven.qed", opts.clone());
        assert_eq!(code, 0, "seven mode {}", mode_name);
        assert_eq!(out, "7\n", "seven mode {}", mode_name);
        let (code, out) = compile_and_run(&dir, "eighteen.qed", opts.clone());
        assert_eq!(code, 0, "eighteen mode {}", mode_name);
        assert_eq!(out, "18\n", "eighteen mode {}", mode_name);
    }

    fs::write(
        dir.join("matrix.qed"),
        r#"import std.vec { Vec, new_vec };
struct Pt { x: int; y: int; }
struct Pf { i: int; a: float; b: float; }
struct Inner { x: int; y: int; }
struct Outer { inner: Inner; tag: int; }
fn add_pt(p: Pt) -> int { return p.x + p.y; }
fn rev_pt(p: Pt) -> int { return p.y + p.x; }
fn mk_pt(x: int, y: int) -> Pt { return Pt { x: x, y: y }; }
fn sum_arr(a: Pt[]) -> int {
    let s = 0;
    for p in a { s += p.x + p.y; }
    return s;
}
fn main() {
    let p = Pt { x: 3, y: 4 };
    println(p.x + p.y);
    println(p.y + p.x);
    println(p.x - p.y);
    println(p.y - p.x);
    println(p.x * p.y);
    println(p.y * p.x);
    println(p.x, p.y);
    let pf = Pf { i: 5, a: 1.5, b: 2.25 };
    println(pf.a + pf.b);
    println(pf.b + pf.a);
    println(pf.a * pf.b);
    println(pf.a + (pf.i as float));
    println((pf.i as float) + pf.b);
    if pf.a < pf.b { println(1); }
    let o = Outer { inner: Inner { x: 10, y: 20 }, tag: 5 };
    println(o.inner.x + o.inner.y);
    println(o.inner.y + o.inner.x);
    println(o.inner.x + o.tag);
    println(o.tag + o.inner.y);
    println(o.inner.x * o.tag);
    let a = [Pt { x: 3, y: 4 }, Pt { x: 5, y: 6 }];
    println(sum_arr(a));
    let q = a[1];
    println(q.x + q.y);
    println(a[0].x + a[0].y);
    let vp = new_vec<Pt>();
    vp.push(p);
    vp.push(Pt { x: 5, y: 6 });
    let g = vp.get(1);
    println(g.x + g.y);
    let g0 = vp.get(0);
    println(g0.x + g0.y);
    println(add_pt(p), rev_pt(p));
    let r = mk_pt(8, 9);
    println(r.x + r.y);
    let h = new Pt { x: 11, y: 12 };
    println(h.x + h.y);
    let pf2 = Pf { i: 2, a: 1.25, b: 3.5 };
    println(pf2.a + pf2.b, pf2.b + pf2.a);
}
"#,
    )
    .unwrap();
    let expected = "7\n7\n-1\n1\n12\n12\n3 4\n3.75\n3.75\n3.375\n6.5\n7.25\n1\n30\n30\n15\n25\n50\n18\n11\n7\n11\n7\n7 7\n17\n23\n4.75 4.75\n";
    for (mode_name, opts) in &modes {
        let (code, out) = compile_and_run(&dir, "matrix.qed", opts.clone());
        assert_eq!(code, 0, "matrix mode {}", mode_name);
        assert_eq!(out, expected, "matrix mode {}", mode_name);
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_x86_value_struct_copy_by_value_and_heap_new_static() {
    let dir = temp_test_dir("x86_vs_copy");
    fs::write(
        dir.join("copy.qed"),
        "struct Pt { x: int; y: int; }\nfn main() { let a = Pt { x: 1, y: 2 }; let b = a; b.x = 9; println(a.x,b.x,b.y); }\n",
    )
    .unwrap();
    fs::write(
        dir.join("heap.qed"),
        "struct Pt { x: int; y: int; }\nfn main() { let a = new Pt { x: 1, y: 2 }; let b = a; b.x = 9; println(a.x,b.x,b.y); }\n",
    )
    .unwrap();

    for target in [Target::X86_64Linux, Target::X86_64Windows] {
        let (asm, _) = qed::compile_to_asm_with_opt(
            &dir.join("copy.qed"),
            target,
            VerifyMode::Hybrid,
            false,
            &OptConfig::default(),
            &ProtectConfig::default(),
        )
        .unwrap();
        let body = asm_main_body(&asm);
        assert!(
            !body.contains("calloc") && !body.contains("malloc") && !body.contains("realloc"),
            "{} main must copy value structs on the frame without heap allocation:\n{}",
            target.name(),
            body
        );
        assert!(
            body.contains("qword ptr") && body.matches("mov ").count() >= 10,
            "{} main should emit real frame copy instructions:\n{}",
            target.name(),
            body
        );

        let (asm_heap, _) = qed::compile_to_asm_with_opt(
            &dir.join("heap.qed"),
            target,
            VerifyMode::Hybrid,
            false,
            &OptConfig::default(),
            &ProtectConfig::default(),
        )
        .unwrap();
        let heap_body = asm_main_body(&asm_heap);
        assert!(
            heap_body.contains("calloc"),
            "{} `new Pt` must keep shared heap pointer behavior:\n{}",
            target.name(),
            heap_body
        );
    }

    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    {
        let (code, out) = compile_and_run(&dir, "copy.qed", BuildOptions::default());
        assert_eq!(code, 0);
        assert_eq!(out, "1 9 2\n");
        let (code, out) = compile_and_run(&dir, "heap.qed", BuildOptions::default());
        assert_eq!(code, 0);
        assert_eq!(out, "9 9 2\n");
    }
    let _ = fs::remove_dir_all(&dir);
}

fn asm_main_body(asm: &str) -> &str {
    let start = asm
        .find("\nmain:\n")
        .map(|i| i + 1)
        .unwrap_or_else(|| panic!("missing main label in asm:\n{}", asm));
    let tail = &asm[start..];
    let end = tail
        .find("\n.Lret_fn_")
        .unwrap_or(tail.len());
    &tail[..end]
}

fn assert_hybrid_rejects_or_traps(
    dir: &Path,
    name: &str,
    forbidden_output: &str,
) {
    match qed::verify_file(&dir.join(name), VerifyMode::Hybrid, true) {
        Ok(rep) => {
            assert_eq!(
                rep.disproven_count(),
                0,
                "{}: alias/nested loss must not fabricate a model: {:?}",
                name,
                rep.obligations
            );
            assert!(
                rep.runtime_count() >= 1,
                "{}: expected real runtime obligation: {:?}",
                name,
                rep.obligations
            );
            let (code, out) = compile_and_run(dir, name, BuildOptions::default());
            assert_ne!(code, 0, "{}: runtime check must abort", name);
            assert!(
                !out.contains(forbidden_output),
                "{}: wrong result printed before abort: {:?}",
                name,
                out
            );
        }
        Err(e) => {
            assert!(
                matches!(e.code, "E0400" | "E0402" | "E0405"),
                "{}: unexpected hybrid error: {:?}",
                name,
                e
            );
        }
    }
}

#[test]
fn test_nested_object_mutation_through_calls_soundness_and_precision() {
    let dir = temp_test_dir("nested_obj_calls");

    // 1. Direct nested field write through a call must update the caller's
    // already-saved alias `c = h.child`.
    fs::write(
        dir.join("holder_field.qed"),
        "struct Cell { n: int; }\nstruct Holder { own child: *Cell; }\nfn update(h: *Holder) { h.child.n = 20; }\nfn main() {\n    let h = new Holder { child: new Cell { n: 10 } };\n    let c = h.child;\n    update(h);\n    prove(c.n == 10);\n    println(c.n);\n}\n",
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("holder_field.qed"), VerifyMode::Strict, true)
        .expect_err("nested write via update(h) must invalidate c.n");
    assert_eq!(err.code, "E0400", "holder_field: {:?}", err);
    assert_eq_span_line(&err, 8);
    assert_hybrid_rejects_or_traps(&dir, "holder_field.qed", "\n20\n");

    // 2. Vec nested through holder: wipe(h) clears the same Vec saved in `v`.
    fs::write(
        dir.join("holder_vec.qed"),
        "import std.vec { Vec, new_vec };\nstruct Holder { own child: *Vec<int>; }\nfn wipe(h: *Holder) { h.child.clear(); }\nfn main() {\n    let h = new Holder { child: new_vec<int>() };\n    let v = h.child;\n    v.push(7);\n    wipe(h);\n    println(v.len, v.get(0));\n}\n",
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("holder_vec.qed"), VerifyMode::Strict, true)
        .expect_err("nested clear via wipe(h) must invalidate get(0) precondition");
    assert_eq!(err.code, "E0402", "holder_vec: {:?}", err);
    assert_hybrid_rejects_or_traps(&dir, "holder_vec.qed", "0 7");

    // 3. Two levels of nested pointer fields.
    fs::write(
        dir.join("two_levels.qed"),
        "struct Cell { n: int; }\nstruct Mid { own child: *Cell; }\nstruct Top { own mid: *Mid; }\nfn update_top(t: *Top) { t.mid.child.n = 25; }\nfn main() {\n    let t = new Top { mid: new Mid { child: new Cell { n: 10 } } };\n    let c = t.mid.child;\n    update_top(t);\n    prove(c.n == 10);\n    println(c.n);\n}\n",
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("two_levels.qed"), VerifyMode::Strict, true)
        .expect_err("two-level nested write must invalidate c.n");
    assert_eq!(err.code, "E0400", "two_levels: {:?}", err);
    assert_hybrid_rejects_or_traps(&dir, "two_levels.qed", "\n25\n");

    // 4. Two local references to the same descendant must both be invalidated.
    fs::write(
        dir.join("shared_descendant.qed"),
        "struct Cell { n: int; }\nstruct Holder { own child: *Cell; }\nfn update(h: *Holder) { h.child.n = 20; }\nfn main() {\n    let h = new Holder { child: new Cell { n: 10 } };\n    let c = h.child;\n    let d = h.child;\n    update(h);\n    prove(d.n == 10);\n    println(c.n, d.n);\n}\n",
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("shared_descendant.qed"), VerifyMode::Strict, true)
        .expect_err("write via h must invalidate every alias of the shared child");
    assert_eq!(err.code, "E0400", "shared_descendant: {:?}", err);
    assert_hybrid_rejects_or_traps(&dir, "shared_descendant.qed", "20 20");

    // 5. Wrapper around a mutating call propagates the nested effect.
    fs::write(
        dir.join("wrapper_nested.qed"),
        "struct Cell { n: int; }\nstruct Holder { own child: *Cell; }\nfn update(h: *Holder) { h.child.n = 20; }\nfn wrap(h: *Holder) { update(h); }\nfn main() {\n    let h = new Holder { child: new Cell { n: 10 } };\n    let c = h.child;\n    wrap(h);\n    prove(c.n == 10);\n    println(c.n);\n}\n",
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("wrapper_nested.qed"), VerifyMode::Strict, true)
        .expect_err("wrapper must preserve nested mutation effect");
    assert_eq!(err.code, "E0400", "wrapper_nested: {:?}", err);
    assert_hybrid_rejects_or_traps(&dir, "wrapper_nested.qed", "\n20\n");

    // 6. Nested effect inside a loop.
    fs::write(
        dir.join("loop_nested.qed"),
        "struct Cell { n: int; }\nstruct Holder { own child: *Cell; }\nfn update(h: *Holder) { h.child.n = 20; }\nfn repeat(h: *Holder) { for i in 0..2 { update(h); } }\nfn main() {\n    let h = new Holder { child: new Cell { n: 10 } };\n    let c = h.child;\n    repeat(h);\n    prove(c.n == 10);\n    println(c.n);\n}\n",
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("loop_nested.qed"), VerifyMode::Strict, true)
        .expect_err("loop calling update must invalidate nested fact");
    assert_eq!(err.code, "E0400", "loop_nested: {:?}", err);
    assert_hybrid_rejects_or_traps(&dir, "loop_nested.qed", "\n20\n");

    // 7. Unknown/external call reachable through a nested pointer invalidates
    // the descendant but not a provably independent fresh Holder.
    fs::write(
        dir.join("unknown_call.qed"),
        "struct Cell { n: int; }\nstruct Holder { own child: *Cell; }\nextern fn ext(h: *Holder);\nfn main() {\n    let h = new Holder { child: new Cell { n: 10 } };\n    let c = h.child;\n    ext(h);\n    prove(c.n == 10);\n    println(c.n);\n}\n",
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("unknown_call.qed"), VerifyMode::Strict, true)
        .expect_err("unknown call may mutate nested object reachable from h");
    assert_eq!(err.code, "E0400", "unknown_call: {:?}", err);
    match qed::verify_file(&dir.join("unknown_call.qed"), VerifyMode::Hybrid, true) {
        Ok(rep) => {
            assert_eq!(rep.disproven_count(), 0);
            assert!(rep.runtime_count() >= 1, "unknown call must emit runtime check");
        }
        Err(e) => assert!(matches!(e.code, "E0400" | "E0402" | "E0405"), "{:?}", e),
    }

    // 8. Positive: updating another fresh Holder keeps facts about the first.
    fs::write(
        dir.join("other_holder.qed"),
        "struct Cell { n: int; }\nstruct Holder { own child: *Cell; }\nfn update(h: *Holder) { h.child.n = 20; }\nfn main() {\n    let h1 = new Holder { child: new Cell { n: 10 } };\n    let c1 = h1.child;\n    let h2 = new Holder { child: new Cell { n: 30 } };\n    update(h2);\n    prove(c1.n == 10);\n    println(c1.n);\n}\n",
    )
    .unwrap();
    let rep = qed::verify_file(&dir.join("other_holder.qed"), VerifyMode::Strict, true)
        .unwrap_or_else(|e| panic!("independent fresh Holder must keep c1.n proof: {}", e));
    assert_eq!(rep.runtime_count(), 0);
    let (code, out) = compile_and_run(
        &dir,
        "other_holder.qed",
        BuildOptions {
            verify_mode: Some(VerifyMode::Strict),
            ..Default::default()
        },
    );
    assert_eq!(code, 0);
    assert_eq!(out, "10\n");

    // 9. Positive: a pure read of a nested field must not destroy its fact.
    fs::write(
        dir.join("read_nested.qed"),
        "struct Cell { n: int; }\nstruct Holder { own child: *Cell; }\nfn read(h: *Holder) -> int { return h.child.n; }\nfn main() {\n    let h = new Holder { child: new Cell { n: 10 } };\n    let c = h.child;\n    let seen = read(h);\n    prove(c.n == 10);\n    println(seen, c.n);\n}\n",
    )
    .unwrap();
    let rep = qed::verify_file(&dir.join("read_nested.qed"), VerifyMode::Strict, true)
        .unwrap_or_else(|e| panic!("read-only nested call must preserve c.n proof: {}", e));
    assert_eq!(rep.runtime_count(), 0);
    let (code, out) = compile_and_run(
        &dir,
        "read_nested.qed",
        BuildOptions {
            verify_mode: Some(VerifyMode::Strict),
            ..Default::default()
        },
    );
    assert_eq!(code, 0);
    assert_eq!(out, "10 10\n");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_x86_64_hidden_sret_eighth_argument_stack_slot() {
    let dir = temp_test_dir("x86_sret_stack");
    fs::write(
        dir.join("make_point.qed"),
        "struct Pt { x: int; y: int; }\nfn make_point(a: int,b: int,c: int,d: int,e: int,f: int,g: int,h: int) -> Pt {\n    return Pt { x: a+b+c+d, y: e+f+g+h };\n}\nfn main() -> int { let p = make_point(1,2,3,4,5,6,7,8); return p.x*10+p.y; }\n",
    )
    .unwrap();
    fs::write(
        dir.join("weighted.qed"),
        r#"struct Pt { x: int; y: int; }
fn weighted(a: int,b: int,c: int,d: int,e: int,f: int,g: int,h: int) -> Pt {
    return Pt { x: a + b*10 + c*100 + d*1000, y: e + f*10 + g*100 + h*1000 };
}
fn scalar(a: int,b: int,c: int,d: int,e: int,f: int,g: int,h: int) -> int {
    return a + b*10 + c*100 + d*1000 + e*10000 + f*100000 + g*1000000 + h*10000000;
}
fn combine(p: Pt, q: Pt) -> Pt { return Pt { x: p.x + q.x, y: p.y + q.y }; }
fn main() -> int {
    let p = weighted(1,2,3,4,5,6,7,8);
    assert(p.x == 4321 && p.y == 8765, "weighted point");
    let q = combine(p, p);
    assert(q.x == 8642 && q.y == 17530, "struct parameter combine");
    assert(scalar(1,2,3,4,5,6,7,8) == 87654321, "weighted scalar");
    return 0;
}
"#,
    )
    .unwrap();

    #[cfg(all(target_arch = "x86_64", target_os = "linux"))]
    {
        for opts in [
            BuildOptions::default(),
            BuildOptions {
                opt: OptConfig { enabled: false },
                ..Default::default()
            },
            BuildOptions {
                protect: ProtectConfig {
                    enabled: true,
                    seed: Some(1337),
                },
                ..Default::default()
            },
            BuildOptions {
                opt: OptConfig { enabled: false },
                protect: ProtectConfig {
                    enabled: true,
                    seed: Some(42),
                },
                ..Default::default()
            },
        ] {
            let (code, out) = compile_and_run(&dir, "make_point.qed", opts.clone());
            assert_eq!(code, 126, "native x86_64-linux result; stdout={:?}", out);
            assert_eq!(out, "");
            let (code, out) = compile_and_run(&dir, "weighted.qed", opts);
            assert_eq!(code, 0, "weighted x86_64-linux; stdout={:?}", out);
            assert_eq!(out, "");
        }
    }

    #[cfg(not(all(target_arch = "x86_64", target_os = "linux")))]
    {
        for name in ["make_point.qed", "weighted.qed"] {
            let (asm, _) = qed::compile_to_asm_with_opt(
                &dir.join(name),
                Target::X86_64Linux,
                VerifyMode::Hybrid,
                false,
                &OptConfig::default(),
                &ProtectConfig::default(),
            )
            .unwrap();
            let body = asm_main_body(&asm);
            let call_pos = body
                .find("call qed_")
                .unwrap_or_else(|| panic!("missing call in {} main:\n{}", name, body));
            let pre_call = &body[..call_pos];
            assert!(
                pre_call.contains("[rsp]")
                    && pre_call.contains("[rsp + 8]")
                    && pre_call.contains("[rsp + 16]"),
                "{}: all three stack words must be populated before the call:\n{}",
                name,
                body
            );
        }
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_short_std_imports_resolution_and_precedence() {
    let dir = temp_test_dir("short_imports");
    fs::write(
        dir.join("main.qed"),
        r#"import math as m;
import math { clamp_i };
import vec { Vec };
import std.vec as v;
import "local_url.qed" as local;
fn main() {
    let xs: *Vec<int> = v.new_vec<int>();
    xs.push(9);
    println(m.clamp_i(15, 0, 9), clamp_i(-1, 0, 4), xs.get(0), local.local_id());
}
"#,
    )
    .unwrap();
    fs::write(dir.join("local_url.qed"), "fn local_id() -> int { return 22; }\n").unwrap();
    let (code, out) = compile_and_run(&dir, "main.qed", BuildOptions::default());
    assert_eq!(code, 0);
    assert_eq!(out, "9 0 9 22\n");

    // Local module wins over bare std fallback; explicit std.net/std.math still chooses std.
    fs::create_dir_all(dir.join("local_net")).unwrap();
    fs::write(dir.join("local_net/net.qed"), "fn local_id() -> int { return 17; }\n").unwrap();
    fs::write(
        dir.join("local_net/main.qed"),
        "import net;\nimport std.math as m;\nfn main() { println(net.local_id(), m.clamp_i(8, 0, 4)); }\n",
    )
    .unwrap();
    let (code, out) = compile_and_run(&dir, "local_net/main.qed", BuildOptions::default());
    assert_eq!(code, 0);
    assert_eq!(out, "17 4\n");

    // String path imports never fall back to std, nested paths never fall back either.
    fs::write(dir.join("bad_string.qed"), "import \"math.qed\";\nfn main() {}\n").unwrap();
    let err = qed::verify_file(&dir.join("bad_string.qed"), VerifyMode::Hybrid, true)
        .expect_err("string path import must not use std fallback");
    assert_eq!(err.code, "E0250");
    fs::write(dir.join("bad_nested.qed"), "import company.math;\nfn main() {}\n").unwrap();
    let err = qed::verify_file(&dir.join("bad_nested.qed"), VerifyMode::Hybrid, true)
        .expect_err("nested import must not use std fallback");
    assert_eq!(err.code, "E0250");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_std_url_encode_decode_param() {
    let dir = temp_test_dir("std_url");
    fs::write(
        dir.join("main.qed"),
        r#"import url;
import result { Result };
fn show(r: Result<str, url.DecodeError>) {
    match r {
        Result.Ok(x) => { println(x); }
        Result.Err(e) => { println("bad"); }
    }
}
fn main() {
    println(url.encode("AZaz~_.-09 a b+c/%?#=&"));
    println(url.encode("Москва/שָׁלוֹם 🌍"));
    println(url.encode(""));
    show(url.decode("a%20b+c"));
    show(url.decode("%d0%af"));
    show(url.decode("%00"));
    show(url.decode("%"));
    show(url.decode("%C0%80"));
    show(url.decode("%FF"));
    println(url.param("https://x/p", "q k", "a&b"));
    println(url.param("https://x/?n=1#t", "q k", "a&b"));
    println(url.param("https://x/?#t", "q k", "a&b"));
    println(url.param("https://x/?a=1&", "q k", "a&b"));
}
"#,
    )
    .unwrap();
    let (code, out) = compile_and_run(&dir, "main.qed", BuildOptions::default());
    assert_eq!(code, 0);
    assert_eq!(
        out,
        "AZaz~_.-09%20a%20b%2Bc%2F%25%3F%23%3D%26\n%D0%9C%D0%BE%D1%81%D0%BA%D0%B2%D0%B0%2F%D7%A9%D6%B8%D7%81%D7%9C%D7%95%D6%B9%D7%9D%20%F0%9F%8C%8D\n\na b+c\nЯ\nbad\nbad\nbad\nbad\nhttps://x/p?q%20k=a%26b\nhttps://x/?n=1&q%20k=a%26b#t\nhttps://x/?q%20k=a%26b#t\nhttps://x/?a=1&q%20k=a%26b\n"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_std_net_local_http_and_validation() {
    let dir = temp_test_dir("std_net");
    use std::io::{Read, Write};
    use std::net::TcpListener;
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    let server = std::thread::spawn(move || {
        for stream in listener.incoming().take(3) {
            let mut s = stream.unwrap();
            s.set_read_timeout(Some(std::time::Duration::from_secs(3))).unwrap();
            let mut buf = Vec::new();
            let mut tmp = [0u8; 1024];
            loop {
                let n = s.read(&mut tmp).unwrap_or(0);
                if n == 0 { break; }
                buf.extend_from_slice(&tmp[..n]);
                if buf.windows(4).any(|w| w == b"\r\n\r\n") {
                    // Read declared body if any.
                    let text = String::from_utf8_lossy(&buf).to_string();
                    let need = text
                        .lines()
                        .find_map(|l| l.strip_prefix("Content-Length: "))
                        .and_then(|v| v.trim().parse::<usize>().ok())
                        .unwrap_or(0);
                    let head_end = buf.windows(4).position(|w| w == b"\r\n\r\n").unwrap() + 4;
                    while buf.len() < head_end + need {
                        let m = s.read(&mut tmp).unwrap_or(0);
                        if m == 0 { break; }
                        buf.extend_from_slice(&tmp[..m]);
                    }
                    break;
                }
            }
            let req = String::from_utf8_lossy(&buf).to_string();
            let first = req.lines().next().unwrap_or("");
            let path = first.split_whitespace().nth(1).unwrap_or("/");
            let (status, body, extra): (&str, String, &str) = if path == "/hello" {
                ("200 OK", "привет".to_string(), "X-Qed-Test: good\r\n")
            } else if path.starts_with("/echo") {
                let head_end = buf.windows(4).position(|w| w == b"\r\n\r\n").unwrap_or(buf.len()) + 4;
                let body = String::from_utf8_lossy(&buf[head_end..]).to_string();
                ("200 OK", format!("ECHO:{}", body), "Content-Type: text/plain\r\n")
            } else if path == "/missing" {
                ("404 Not Found", "missing".to_string(), "")
            } else {
                ("503 Service Unavailable", "busy".to_string(), "")
            };
            let resp = format!(
                "HTTP/1.1 {}\r\n{}Content-Length: {}\r\nConnection: close\r\n\r\n{}",
                status, extra, body.as_bytes().len(), body
            );
            let _ = s.write_all(resp.as_bytes());
        }
    });
    fs::write(
        dir.join("main.qed"),
        format!(
            r#"import net;
import url;
fn main() {{
    let u = url.param("http://127.0.0.1:{port}/hello", "q", "я +&");
    let r = net.get("http://127.0.0.1:{port}/hello");
    println(r.ok(), r.status, r.error.len, r.body, r.header("x-qed-test"), r.header("absent").len);
    let bad = net.get("http://127.0.0.1:{port}/missing");
    println(bad.ok(), bad.status, bad.body);
    let h = ["X-Name: qed", "Content-Type: text/plain"];
    let p = net.request("POST", "http://127.0.0.1:{port}/echo", h, "hi", 2000);
    println(p.ok(), p.status, p.body);
    let e = net.get("ftp://127.0.0.1/bad");
    println(e.ok(), e.status, e.body.len, e.error);
    let eh = ["Host: evil"];
    let b = net.request("GET", "http://127.0.0.1:{port}/hello", eh, "", 1000);
    println(b.ok(), b.status, b.error);
}}
"#,
            port = port
        ),
    )
    .unwrap();
    let (code, out) = compile_and_run(&dir, "main.qed", BuildOptions::default());
    let _ = server.join();
    assert_eq!(code, 0);
    assert_eq!(
        out,
        "true 200 0 привет good 0\nfalse 404 missing\ntrue 200 ECHO:hi\nfalse 0 0 invalid_url\nfalse 0 invalid_header\n"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_std_net_tls_failure_and_bad_ca_report_tls() {
    let dir = temp_test_dir("std_net_tls_fail");
    use std::io::{Read, Write};
    use std::net::TcpListener;
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    std::thread::spawn(move || {
        if let Some(Ok(mut s)) = listener.incoming().next() {
            let mut buf = [0u8; 512];
            let _ = s.read(&mut buf);
            let _ = s.write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok");
        }
    });
    fs::write(
        dir.join("tls_fail.qed"),
        format!(
            "import net;\nfn main() {{ let r = net.get(\"https://127.0.0.1:{}/hello\"); println(r.ok(), r.status, r.body.len, r.error); }}\n",
            port
        ),
    )
    .unwrap();
    let bin = bin_path(&dir, "tls_fail_bin");
    qed::compile_to_binary(
        &dir.join("tls_fail.qed"),
        &bin,
        &BuildOptions::default(),
    )
    .unwrap();
    let output = Command::new(&bin)
        .env_remove("http_proxy")
        .env_remove("https_proxy")
        .env_remove("ALL_PROXY")
        .env("NO_PROXY", "*")
        .env("QED_NET_CA_FILE", "/nonexistent/qed-ca-file.pem")
        .output()
        .unwrap();
    assert!(output.status.success(), "stderr: {}", String::from_utf8_lossy(&output.stderr));
    let out = String::from_utf8_lossy(&output.stdout).replace("\r\n", "\n");
    assert_eq!(out, "false 0 0 tls\n");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_std_json_parse_pointer_quote_and_lifetime() {
    let dir = temp_test_dir("std_json");
    fs::write(
        dir.join("main.qed"),
        r#"import json;
fn main() {
    let d = json.parse("{\"users\":[{\"name\":\"Аня\",\"id\":7}],\"active\":true,\"nil\":null}");
    println(d.ok(), d.error.len, d.length("/users"), d.text("/users/0/name", "?"), d.integer("/users/0/id", -1), d.boolean("/active", false), d.has("/nil"), d.is_null("/nil"));
    let s = d.text("/users/0/name", "fallback");
    free(d);
    println(s);

    let bad = json.parse("{\"a\":1,\"a\":2}");
    println(bad.ok(), bad.error.len > 0, bad.has(""), bad.integer("", 42), bad.text("", "fb"));
    free(bad);

    let deep = json.parse("{\"a\":{\"b\":[10,20]}}");
    println(deep.integer("/a/b/1", 0), deep.text("/a~1b", "miss"), deep.number("/a/b/0", 0.0));
    free(deep);

    for i in 0..4 {
        let q = "";
        if i == 1 { q = "a\"b\\c"; }
        if i == 2 { q = "line\nnext\tend"; }
        if i == 3 { q = "Москва 🌍"; }
        let quoted = json.quote(q);
        let back = json.parse(quoted);
        println(back.ok(), back.text("", "bad"));
        free(back);
    }
}
"#,
    )
    .unwrap();
    let (code, out) = compile_and_run(&dir, "main.qed", BuildOptions::default());
    assert_eq!(code, 0);
    assert_eq!(
        out,
        "true 0 1 Аня 7 true true true\nАня\nfalse true false 42 fb\n20 miss 10\ntrue \ntrue a\"b\\c\ntrue line\nnext\tend\ntrue Москва 🌍\n"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_std_json_limits_edges_and_truncated_prefixes() {
    let dir = temp_test_dir("std_json_edges");
    // Documents used to be limited to 4 MiB. Now both sides of it are read.
    let big_ok = format!("\"{}\"", "x".repeat(4 * 1024 * 1024 - 2));
    let big_over = format!("\"{}\"", "x".repeat(4 * 1024 * 1024 - 1));
    assert_eq!(big_ok.len(), 4 * 1024 * 1024);
    assert_eq!(big_over.len(), 4 * 1024 * 1024 + 1);
    let ok_path = dir.join("big_ok.json");
    let over_path = dir.join("big_over.json");
    fs::write(&ok_path, big_ok).unwrap();
    fs::write(&over_path, big_over).unwrap();
    fs::write(
        dir.join("main.qed"),
        format!(
            r#"import json;
import std.fs;
import std.str as str;
fn main() {{
    let a = json.parse(fs.read_file({ok}));
    println(a.ok(), a.error.len);
    free(a);

    let b = json.parse(fs.read_file({over}));
    println(b.ok(), b.error.len > 0, b.has(""), b.integer("", 5));
    free(b);

    let c = json.parse("{{\"a\":{{\"a\":1}},\"b\":{{\"a\":2}}}}");
    println(c.ok(), c.integer("/a/a", 0), c.integer("/b/a", 0));
    free(c);

    let d = json.parse("[9223372036854775807,-9223372036854775808,9223372036854775808,-9223372036854775809,1e309,1e-400]");
    println(d.ok(), d.integer("/0", 0), d.integer("/1", 0), d.integer("/2", 99), d.integer("/3", 99), d.number("/4", -1.0), d.number("/5", -1.0));
    free(d);

    let s = json.parse("\"abc\\n\\u041f\"");
    let t1 = s.text("", "x");
    let t2 = s.text("", "y");
    free(s);
    println(t1 == t2, t1.len, t2.len);

    let valid = "{{\"a\":[1,2]}}";
    let ok_count = 0;
    let i = 0;
    while i < valid.len {{
        let pref = str.slice(valid, 0, i);
        let p = json.parse(pref);
        if p.ok() {{
            ok_count += 1;
        }}
        free(p);
        i += 1;
    }}
    println(ok_count);
}}
"#,
            ok = format!("{:?}", ok_path.to_string_lossy()),
            over = format!("{:?}", over_path.to_string_lossy()),
        ),
    )
    .unwrap();
    let (code, out) = compile_and_run(&dir, "main.qed", BuildOptions::default());
    assert_eq!(code, 0);
    assert_eq!(
        out,
        "true 0\ntrue false true 5\ntrue 1 2\ntrue 9223372036854775807 -9223372036854775808 99 99 -1 0\ntrue 6 6\n0\n"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_std_net_sequential_100_requests_nolen_and_post_no_retry() {
    let dir = temp_test_dir("std_net_load");
    use std::io::{Read, Write};
    use std::net::TcpListener;
    use std::sync::mpsc;
    use std::time::Duration;

    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    let (tx, rx) = mpsc::channel();
    let server = std::thread::spawn(move || {
        let mut count = 0usize;
        for stream in listener.incoming().take(101) {
            let mut s = stream.unwrap();
            s.set_read_timeout(Some(Duration::from_secs(3))).unwrap();
            let mut buf = Vec::new();
            let mut tmp = [0u8; 1024];
            loop {
                let n = s.read(&mut tmp).unwrap_or(0);
                if n == 0 { break; }
                buf.extend_from_slice(&tmp[..n]);
                if buf.windows(4).any(|w| w == b"\r\n\r\n") { break; }
            }
            let req = String::from_utf8_lossy(&buf);
            let path = req.lines().next().unwrap_or("").split_whitespace().nth(1).unwrap_or("/");
            let resp = if path == "/nolen" {
                "HTTP/1.1 200 OK\r\nConnection: close\r\n\r\nrawbody".to_string()
            } else if path == "/ok" {
                "HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: close\r\n\r\nok"
                    .to_string()
            } else {
                "HTTP/1.1 404 Not Found\r\nContent-Length: 7\r\nConnection: close\r\n\r\nmissing"
                    .to_string()
            };
            let _ = s.write_all(resp.as_bytes());
            count += 1;
        }
        let _ = tx.send(count);
    });
    fs::write(
        dir.join("load.qed"),
        format!(
            r#"import net;
fn main() {{
    let base = "http://127.0.0.1:{port}";
    let n = net.get(base + "/nolen");
    println(n.ok(), n.status, n.body);
    let okurl = base + "/ok";
    let badurl = base + "/missing";
    let oks = 0;
    let bads = 0;
    for i in 0..50 {{
        let a = net.get(okurl);
        if a.status == 200 && a.body == "ok" && a.error.len == 0 {{
            oks += 1;
        }}
        let b = net.get(badurl);
        if b.status == 404 && b.body == "missing" && b.error.len == 0 {{
            bads += 1;
        }}
    }}
    println(oks, bads);
}}
"#,
            port = port
        ),
    )
    .unwrap();
    let (code, out) = compile_and_run(&dir, "load.qed", BuildOptions::default());
    assert_eq!(code, 0);
    assert_eq!(out, "true 200 rawbody\n50 50\n");
    let seen = rx.recv_timeout(Duration::from_secs(5)).unwrap();
    server.join().unwrap();
    assert_eq!(seen, 101, "expected exactly 101 sequential GETs");

    // A truncated POST response must not be retried automatically.
    let listener2 = TcpListener::bind("127.0.0.1:0").unwrap();
    let port2 = listener2.local_addr().unwrap().port();
    let (tx2, rx2) = mpsc::channel();
    std::thread::spawn(move || {
        let mut requests = 0usize;
        if let Some(Ok(mut s)) = listener2.incoming().next() {
            requests += 1;
            s.set_read_timeout(Some(Duration::from_secs(3))).unwrap();
            let mut buf = Vec::new();
            let mut tmp = [0u8; 1024];
            loop {
                let n = s.read(&mut tmp).unwrap_or(0);
                if n == 0 { break; }
                buf.extend_from_slice(&tmp[..n]);
                if buf.windows(4).any(|w| w == b"\r\n\r\n") { break; }
            }
            let _ = s.write_all(
                b"HTTP/1.1 200 OK\r\nContent-Length: 100\r\nConnection: close\r\n\r\nshort",
            );
        }
        let _ = listener2.set_nonblocking(true);
        let mut retried = false;
        let start = std::time::Instant::now();
        while start.elapsed() < Duration::from_millis(400) {
            match listener2.accept() {
                Ok((_s, _)) => {
                    retried = true;
                    break;
                }
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                    std::thread::sleep(Duration::from_millis(10));
                }
                Err(_) => break,
            }
        }
        let _ = tx2.send((requests, retried));
    });
    fs::write(
        dir.join("post_short.qed"),
        format!(
            "import net;\nfn main() {{ let r = net.post_json(\"http://127.0.0.1:{}/echo\", \"{{\\\"a\\\":1}}\"); println(r.ok(), r.status, r.error); }}\n",
            port2
        ),
    )
    .unwrap();
    let (code, out) = compile_and_run(&dir, "post_short.qed", BuildOptions::default());
    assert_eq!(code, 0);
    assert_eq!(out, "false 0 network\n");
    let (requests, retried) = rx2.recv_timeout(Duration::from_secs(3)).unwrap();
    assert_eq!(requests, 1, "POST must be sent exactly once");
    assert!(!retried, "POST must not be retried after failure");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_stdlib_net_json_url_leak_balance() {
    let dir = temp_test_dir("std_net_json_leaks");
    use std::io::{Read, Write};
    use std::net::TcpListener;
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    std::thread::spawn(move || {
        for stream in listener.incoming().take(6) {
            let mut s = stream.unwrap();
            s.set_read_timeout(Some(std::time::Duration::from_secs(3))).unwrap();
            let mut buf = Vec::new();
            let mut tmp = [0u8; 1024];
            loop {
                let n = s.read(&mut tmp).unwrap_or(0);
                if n == 0 { break; }
                buf.extend_from_slice(&tmp[..n]);
                if buf.windows(4).any(|w| w == b"\r\n\r\n") {
                    let text = String::from_utf8_lossy(&buf).to_string();
                    let need = text
                        .lines()
                        .find_map(|l| l.strip_prefix("Content-Length: "))
                        .and_then(|v| v.trim().parse::<usize>().ok())
                        .unwrap_or(0);
                    let head_end = buf.windows(4).position(|w| w == b"\r\n\r\n").unwrap() + 4;
                    while buf.len() < head_end + need {
                        let m = s.read(&mut tmp).unwrap_or(0);
                        if m == 0 { break; }
                        buf.extend_from_slice(&tmp[..m]);
                    }
                    break;
                }
            }
            let req = String::from_utf8_lossy(&buf);
            let path = req.lines().next().unwrap_or("").split_whitespace().nth(1).unwrap_or("/");
            let (status, body): (&str, &str) = if path == "/profile" {
                ("200 OK", "{\"users\":[{\"name\":\"Аня\"}]}")
            } else if path == "/echo" {
                ("200 OK", "{\"ok\":true}")
            } else {
                ("404 Not Found", "missing")
            };
            let resp = format!(
                "HTTP/1.1 {}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{}",
                status,
                body.as_bytes().len(),
                body
            );
            let _ = s.write_all(resp.as_bytes());
        }
    });
    fs::write(
        dir.join("leaks.qed"),
        format!(
            r#"import net;
import url;
import json;
import std.result {{ Result }};
fn main() {{
    let base = "http://127.0.0.1:{port}";
    let enc = url.encode("Москва/мир +&");
    let dec = url.decode("%D0%AF");
    match move dec {{
        Result.Ok(x) => {{ let n = x.len; }}
        Result.Err(e) => {{ }}
    }}
    let baddec = url.decode("%FF");
    match move baddec {{
        Result.Ok(x) => {{ let n = x.len; }}
        Result.Err(e) => {{ }}
    }}
    let ep = url.param(base + "/profile", "q", "я +&");
    let r = net.get(base + "/profile");
    let d = json.parse(r.body);
    let s = d.text("/users/0/name", "?");
    let miss = d.text("/nope", "fallback");
    let bad = json.parse("{{\"a\":1,\"a\":2}}");
    let bt = bad.text("", "x");
    let r2 = net.get(base + "/missing");
    let r3 = net.post_json(base + "/echo", "{{\"a\":1}}");
    let r4 = net.get("ftp://bad/");
    println(s, miss, bt, r.ok(), r2.status, r3.status, r4.error, enc.len);
}}
"#,
            port = port
        ),
    )
    .unwrap();
    for (name, opts) in [
        ("default", BuildOptions::default()),
        (
            "safe",
            BuildOptions {
                protect: ProtectConfig {
                    enabled: true,
                    seed: Some(7),
                },
                ..Default::default()
            },
        ),
    ] {
        let bin = bin_path(&dir, &format!("leak_{}", name));
        qed::compile_to_binary(&dir.join("leaks.qed"), &bin, &opts)
            .unwrap_or_else(|e| panic!("compile {} leaks binary: {}", name, e));
        leaks::assert_no_leaks(name, &bin);
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_manual_free_drops_owned_struct_fields_without_leaks() {
    let dir = temp_test_dir("manual_free_struct");
    fs::write(
        dir.join("main.qed"),
        r#"import json;
import net;
struct Plain { own s: str; n: int; }
fn make_plain() -> *Plain {
    let s = json.quote("x");
    return new Plain { s: s, n: 3 };
}
fn main() {
    for i in 0..10 {
        let d = json.parse("0");
        free(d);
    }
    let r = net.get("not-a-url");
    free(r);
    let p = make_plain();
    free(p);
    let a = new int[4];
    free(a);
    let b = json.parse("{\"a\":[1,2]}");
    if true {
        free(b);
    }
    let c = json.parse("{\"k\":1}");
    defer free(c);
}
"#,
    )
    .unwrap();
    // Double free remains a compile-time E0407 error.
    fs::write(
        dir.join("double.qed"),
        "import json;\nfn main() { let d = json.parse(\"0\"); free(d); free(d); }\n",
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("double.qed"), VerifyMode::Hybrid, true)
        .expect_err("double free must be rejected");
    assert_eq!(err.code, "E0407");

    for (name, opts) in [
        ("default", BuildOptions::default()),
        (
            "safe",
            BuildOptions {
                protect: ProtectConfig {
                    enabled: true,
                    seed: Some(11),
                },
                ..Default::default()
            },
        ),
    ] {
        let bin = bin_path(&dir, &format!("manual_free_{}", name));
        qed::compile_to_binary(&dir.join("main.qed"), &bin, &opts)
            .unwrap_or_else(|e| panic!("compile manual free test: {}", e));
        leaks::assert_no_leaks(name, &bin);
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_std_json_number_long_mantissa_normalization_and_subnormal() {
    let dir = temp_test_dir("std_json_number");
    let long_frac = format!("0.{}", "1".repeat(340));
    let long_int_exp = format!("1{}e-320", "0".repeat(320));
    let src = format!(
        r#"import json;
fn main() {{
    let a = json.parse("{long_frac}");
    let av = a.number("", -77.0);
    println(av > 0.111 && av < 0.112);
    let b = json.parse("[1.79e308,-1.79e308,0.1e309,1e309,-2e308]");
    let b0 = b.number("/0", -77.0);
    let b1 = b.number("/1", -77.0);
    let b2 = b.number("/2", -77.0);
    let b3 = b.number("/3", -77.0);
    let b4 = b.number("/4", -77.0);
    println(b0 > 1.78e308 && b0 < 1.80e308, b1 < -1.78e308, b2 > 9.9e307 && b2 < 1.01e308, b3 == -77.0, b4 == -77.0);
    let c = json.parse("{long_int_exp}");
    let cv = c.number("", -77.0);
    println(cv > 0.999 && cv < 1.001);
    let d = json.parse("[1e-320,5e-324,1e-400]");
    let d0 = d.number("/0", -77.0);
    let d1 = d.number("/1", -77.0);
    let d2 = d.number("/2", -77.0);
    println(d0 > 0.0, d1 > 0.0, d2 == 0.0);
}}
"#
    );
    fs::write(dir.join("main.qed"), src).unwrap();
    let (code, out) = compile_and_run(&dir, "main.qed", BuildOptions::default());
    assert_eq!(code, 0);
    assert_eq!(out, "true\ntrue true true true true\ntrue\ntrue true true\n");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_std_json_many_object_keys_and_decoded_duplicates() {
    let dir = temp_test_dir("std_json_keys");
    let mut obj = String::from("{");
    for i in 0..3000 {
        if i > 0 { obj.push(','); }
        obj.push_str(&format!("\"k{}\":{}", i, i));
    }
    obj.push('}');
    fs::write(
        dir.join("main.qed"),
        format!(
            r#"import json;
fn main() {{
    let d = json.parse({lit});
    println(d.ok(), d.length(""), d.integer("/k2999", -1));
    free(d);
    let dup = json.parse("{{\"\\u0061\":1,\"a\":2}}");
    println(dup.ok(), dup.error.len > 0);
    let deep = json.parse("{{\"a\":{{\"b\":1}},\"c\":{{\"b\":2}}}}");
    println(deep.ok(), deep.integer("/a/b", 0), deep.integer("/c/b", 0));
}}
"#,
            lit = RustLit(&obj)
        ),
    )
    .unwrap();
    let (code, out) = compile_and_run(&dir, "main.qed", BuildOptions::default());
    assert_eq!(code, 0);
    assert_eq!(out, "true 3000 2999\nfalse true\ntrue 1 2\n");
    let _ = fs::remove_dir_all(&dir);
}

struct RustLit<'a>(&'a str);
impl std::fmt::Display for RustLit<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "\"{}\"", escape_qed_string(self.0))
    }
}

#[test]
fn test_std_net_malformed_urls_return_invalid_url() {
    let dir = temp_test_dir("std_net_bad_urls");
    fs::write(
        dir.join("main.qed"),
        r#"import net;
fn main() {
    let a = net.get("http://127.0.0.1:99999/");
    let b = net.get("http://[bad");
    let c = net.get("http://host:0/");
    println(a.ok(), a.status, a.error);
    println(b.ok(), b.status, b.error);
    println(c.ok(), c.status, c.error);
}
"#,
    )
    .unwrap();
    let (code, out) = compile_and_run(&dir, "main.qed", BuildOptions::default());
    assert_eq!(code, 0);
    assert_eq!(
        out,
        "false 0 invalid_url\nfalse 0 invalid_url\nfalse 0 invalid_url\n"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_std_json_number_max_f64_rounding_boundaries() {
    let dir = temp_test_dir("std_json_max_f64");
    fs::write(
        dir.join("main.qed"),
        r#"import json;
fn main() {
    let a = json.parse("[1.7976931348623157e308,-1.7976931348623157e308,17.976931348623157e307,0.17976931348623157e309]");
    let maxv = 1.7976931348623157e308;
    let v0 = a.number("/0", -77.0);
    let v1 = a.number("/1", -77.0);
    let v2 = a.number("/2", -77.0);
    let v3 = a.number("/3", -77.0);
    println(v0 == maxv, v1 == -maxv, v2 == maxv, v3 == maxv);
    free(a);
    let b = json.parse("[1.7976931348623158e308,1.7976931348623159e308,-1.7976931348623159e308,1.8e308]");
    let r0 = b.number("/0", -77.0);
    let r1 = b.number("/1", -77.0);
    let r2 = b.number("/2", -77.0);
    let r3 = b.number("/3", -77.0);
    println(r0 == maxv, r1 == -77.0, r2 == -77.0, r3 == -77.0);
    free(b);
}
"#,
    )
    .unwrap();
    let (code, out) = compile_and_run(&dir, "main.qed", BuildOptions::default());
    assert_eq!(code, 0);
    assert_eq!(out, "true true true true\ntrue true true true\n");
    let _ = fs::remove_dir_all(&dir);
}

#[path = "integration/bytes.rs"]
mod bytes;

struct TestDir(PathBuf);

impl Drop for TestDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run_strict_qed(name: &str, src: &str) -> String {
    let dir = TestDir(temp_test_dir(name));
    fs::write(dir.0.join("main.qed"), src).unwrap();
    let opts = BuildOptions {
        verify_mode: Some(VerifyMode::Strict),
        ..Default::default()
    };
    let (code, out) = compile_and_run(&dir.0, "main.qed", opts);
    assert_eq!(code, 0, "{} exited with status {}", name, code);
    out
}

#[path = "integration/net_bytes.rs"]
mod net_bytes;

#[path = "integration/path.rs"]
mod path;

#[path = "integration/fs.rs"]
mod fs_tests;
#[path = "integration/deadlocks.rs"]
mod deadlocks;
#[path = "integration/attempts.rs"]
mod attempts;
#[path = "integration/deep_drops.rs"]
mod deep_drops;
#[path = "integration/text_blocks.rs"]
mod text_blocks;
#[path = "integration/time.rs"]
mod time;
#[path = "integration/random.rs"]
mod random;
#[path = "integration/std_core.rs"]
mod std_core;

#[test]
fn standard_adapters_respect_local_modules_and_transitive_imports() {
    use qed::syntax::loader::load_program;

    let dir = TestDir(temp_test_dir("std_adapters"));
    let entry = dir.0.join("main.qed");
    for module in ["time", "fs", "random", "net"] {
        fs::write(dir.0.join(format!("{}.qed", module)), "fn local() -> int { return 1; }").unwrap();
    }
    fs::write(&entry, "import time; import fs; import random; import net; fn main() {}").unwrap();
    let local = load_program(&entry).unwrap().native;
    assert!(!local.net && !local.fs && !local.time && !local.random);

    fs::write(dir.0.join("helpers.qed"), r#"import std.time as clock;
import std.fs { is_dir };
import std.random as rng;
fn check() -> bool {
    return clock.unix() > 0 && is_dir(".") && rng.range(1, 2) == 1;
}
"#).unwrap();
    fs::write(&entry, "import helpers; fn main() { println(helpers.check()); }").unwrap();
    let native = load_program(&entry).unwrap().native;
    assert!(native.time && native.fs && native.random && !native.net);
    let (code, out) = compile_and_run(&dir.0, "main.qed", BuildOptions::default());
    assert_eq!((code, out), (0, "true\n".into()));
}

#[path = "integration/optimizer.rs"]
mod optimizer;

#[path = "integration/proof_paths.rs"]
mod proof_paths;

#[path = "integration/cli_stability.rs"]
mod cli_stability;

#[path = "integration/codegen_stability.rs"]
mod codegen_stability;

#[path = "integration/leaks.rs"]
mod leaks;
#[path = "integration/prelude.rs"]
mod prelude;
#[path = "integration/clones.rs"]
mod clones;
#[path = "integration/equality.rs"]
mod equality;
#[path = "integration/loops.rs"]
mod loops;
#[path = "integration/let_else.rs"]
mod let_else;
#[path = "integration/lists.rs"]
mod lists;
#[path = "integration/statics.rs"]
mod statics;
#[path = "integration/threads.rs"]
mod threads;
#[path = "integration/tcp.rs"]
mod tcp;
#[path = "integration/waiter.rs"]
mod waiter;
#[path = "integration/server_crowd.rs"]
mod server_crowd;
#[path = "integration/server_failures.rs"]
mod server_failures;
#[path = "integration/tls.rs"]
mod tls;
#[path = "integration/rows.rs"]
mod rows;
#[path = "integration/enum_rows.rs"]
mod enum_rows;
#[path = "integration/show.rs"]
mod show;
#[path = "integration/ranges.rs"]
mod ranges;
#[path = "integration/closures.rs"]
mod closures;
#[path = "integration/function_values.rs"]
mod function_values;
#[path = "integration/type_calls.rs"]
mod type_calls;
#[path = "integration/map_index.rs"]
mod map_index;
#[path = "integration/match_patterns.rs"]
mod match_patterns;
#[path = "integration/nested_enums.rs"]
mod nested_enums;
#[path = "integration/pattern_names.rs"]
mod pattern_names;
#[path = "integration/const_patterns.rs"]
mod const_patterns;
#[path = "integration/enum_fields.rs"]
mod enum_fields;
#[path = "integration/enum_methods.rs"]
mod enum_methods;
#[path = "integration/everyday.rs"]
mod everyday;
#[path = "integration/default_args.rs"]
mod default_args;
#[path = "integration/struct_keys.rs"]
mod struct_keys;
#[path = "integration/test_runner.rs"]
mod test_runner;
#[path = "integration/vec_index.rs"]
mod vec_index;
#[path = "integration/globals.rs"]
mod globals;
#[path = "integration/programs.rs"]
mod programs;
#[path = "integration/projects.rs"]
mod projects;
#[path = "integration/inference.rs"]
mod inference;
#[path = "integration/sema_stability.rs"]
mod sema_stability;

#[path = "integration/frontend_stability.rs"]
mod frontend_stability;

#[path = "integration/solver_stability.rs"]
mod solver_stability;

#[path = "integration/prover_audit.rs"]
mod prover_audit;
#[path = "integration/prover_attacks.rs"]
mod prover_attacks;
#[path = "integration/assert_report.rs"]
mod assert_report;
#[path = "integration/prover_patterns.rs"]
mod prover_patterns;
#[path = "integration/prover_control.rs"]
mod prover_control;
#[path = "integration/prover_enums.rs"]
mod prover_enums;
#[path = "integration/enum_containers.rs"]
mod enum_containers;
#[path = "integration/prover_replay.rs"]
mod prover_replay;
#[path = "integration/natural_fields.rs"]
mod natural_fields;
#[path = "integration/foreign_pointers.rs"]
mod foreign_pointers;
#[path = "integration/prover_places.rs"]
mod prover_places;
#[path = "integration/memory_audit.rs"]
mod memory_audit;

#[cfg(unix)]
#[path = "integration/database.rs"]
mod database;

#[cfg(all(target_os = "macos", target_arch = "aarch64"))]
#[path = "integration/terminal_images.rs"]
mod terminal_images;

#[path = "integration/backend_audit.rs"]
mod backend_audit;

#[path = "integration/aliasing.rs"]
mod aliasing;

#[path = "integration/c_codegen.rs"]
mod c_codegen;
#[path = "integration/pool.rs"]
mod pool;
#[path = "integration/text_keys.rs"]
mod text_keys;
#[path = "integration/interfaces.rs"]
mod interfaces;
#[path = "integration/sealed.rs"]
mod sealed;
#[path = "integration/tuples.rs"]
mod tuples;
#[path = "integration/crossings.rs"]
mod crossings;
#[path = "integration/names.rs"]
mod names;

#[path = "integration/narrow.rs"]
mod narrow;
#[path = "integration/unsigned.rs"]
mod unsigned;
#[path = "integration/cstruct.rs"]
mod cstruct;
#[path = "integration/arrays.rs"]
mod arrays;
#[path = "integration/border.rs"]
mod border;
#[path = "integration/nested_contracts.rs"]
mod nested_contracts;
#[path = "integration/entry_values.rs"]
mod entry_values;
#[path = "integration/pure_contracts.rs"]
mod pure_contracts;
#[path = "integration/self_values.rs"]
mod self_values;
#[path = "integration/value_receivers.rs"]
mod value_receivers;
#[path = "integration/pure_foreign.rs"]
mod pure_foreign;
#[path = "integration/contract_operations.rs"]
mod contract_operations;
#[path = "integration/nested_targets.rs"]
mod nested_targets;
#[path = "integration/given_operands.rs"]
mod given_operands;
#[path = "integration/panic.rs"]
mod panic;
#[path = "integration/units.rs"]
mod units;
#[path = "integration/failure_output.rs"]
mod failure_output;
#[path = "integration/whole_messages.rs"]
mod whole_messages;
#[path = "integration/empty_values.rs"]
mod empty_values;
