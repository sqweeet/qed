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

fn compile_and_run(dir: &Path, entry: &str, opts: BuildOptions) -> (i32, String) {
    let entry_path = dir.join(entry);
    let bin_path = dir.join("app_bin");
    qed::compile_to_binary(&entry_path, &bin_path, &opts)
        .unwrap_or_else(|e| panic!("compilation failed:\n{}", e));

    let output = Command::new(&bin_path)
        .output()
        .expect("failed to run compiled binary");
    let code = output.status.code().unwrap_or(-1);
    let stdout = String::from_utf8_lossy(&output.stdout).to_string();
    (code, stdout)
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
    let bin = dir.join("c_ffi_bin");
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
    let bin = dir.join("xor_bin");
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
    let bin = dir.join("test_bin");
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
    let bin_ver = dir.join("verified_prot");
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
    let bin_nn = dir.join("xor_prot");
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

    let bin = dir.join("wc_bin");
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
    let stdout = String::from_utf8_lossy(&output.stdout);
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
    assert!(asm.contains("call printf@PLT"));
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
        opt_asm.contains("lsl x0, x0, #3") || opt_asm.contains("shl rax, 3"),
        "expected x * 8 to be strength-reduced to shift by 3!"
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

    let bin_path = dir.join("hardened_app");
    qed::compile_to_binary(
        &dir.join("main.qed"),
        &bin_path,
        &BuildOptions {
            protect: ProtectConfig {
                enabled: true,
                seed: Some(2026),
            },
            ..Default::default()
        },
    )
    .unwrap_or_else(|e| panic!("safe v2 compile failed:\n{}", e));

    let bytes = fs::read(&bin_path).expect("failed to read hardened binary");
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

    let out = Command::new(&bin_path).output().expect("failed to run hardened binary");
    assert!(out.status.success(), "hardened binary crashed: {:?}", out);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(stdout, "QED_SUPER_SECRET_TOKEN_998877 true 1307\n");

    let _ = fs::remove_dir_all(&dir);
}
