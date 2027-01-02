use super::*;

pub(crate) fn asm(entry: &Path, target: Target, enabled: bool) -> String {
    qed::compile_to_asm_with_opt(
        entry,
        target,
        VerifyMode::Hybrid,
        false,
        &OptConfig { enabled },
        &ProtectConfig::default(),
    )
    .unwrap()
    .0
}

fn function<'a>(text: &'a str, label: &str) -> &'a str {
    text.split_once(&format!("{}:\n", label))
        .unwrap_or_else(|| panic!("missing {label}"))
        .1
        .split("\n\n")
        .next()
        .unwrap()
}

#[test]
fn wordcount_inlines_tag_enum_despite_aggregate_imports() {
    let entry = Path::new("examples/wordcount/main.qed");
    for target in [Target::Arm64Macos, Target::X86_64Linux, Target::X86_64Windows] {
        let optimized = asm(entry, target, true);
        let classify = function(&optimized, "__classify");
        assert!(!classify.contains("x29") && !classify.contains("rbp"), "{classify}");
        let call = |text: &str| text.lines().any(|l| l.trim_end().ends_with("__classify"));
        assert!(!call(&optimized), "{target:?} still calls classify");
        assert!(call(&asm(entry, target, false)), "{target:?} missing baseline call");
    }

    let dir = TestDir(temp_test_dir("wordcount_enum"));
    let exe = bin_path(&dir.0, "wc");
    let input = dir.0.join("words.txt");
    qed::compile_to_binary(entry, &exe, &BuildOptions::default()).unwrap();
    for (bytes, expected) in [
        ("a b\nc\t\rd\n", "lines: 2 words: 4 bytes: 9 checksum: 15"),
        ("", "lines: 0 words: 0 bytes: 0 checksum: 0"),
        ("a\0b\tc\n", "lines: 1 words: 2 bytes: 6 checksum: 9"),
    ] {
        fs::write(&input, bytes).unwrap();
        let output = Command::new(&exe).arg(&input).output().unwrap();
        assert!(output.status.success());
        assert_eq!(String::from_utf8_lossy(&output.stdout).trim(), expected);
    }
}

#[test]
fn scalar_enum_tail_calls_and_aggregate_abi_coexist() {
    let dir = TestDir(temp_test_dir("enum_tail"));
    let entry = dir.0.join("main.qed");
    fs::write(&entry, r#"
enum Bit { Off, On }
enum Value { None, Some(int) }
struct Point { x: int, y: int }
fn flip(n: int, bit: Bit) -> Bit {
    if n <= 0 { return bit; }
    if bit == Bit.Off { return flip(n - 1, Bit.On); }
    return flip(n - 1, Bit.Off);
}
fn point(x: int) -> Point { return Point { x: x, y: x + 1 }; }
fn wrap(x: int) -> Value { return Value.Some(x); }
fn packed(x: int) -> int {
    let p = point(x);
    let v = wrap(p.y);
    match v {
        Value.Some(n) => { return n; }
        Value.None => { return -1; }
    }
}
fn main() -> int {
    println(flip(101, Bit.Off) == Bit.On, packed(41));
    return 0;
}
"#).unwrap();
    let text = asm(&entry, Target::Arm64Macos, true);
    assert!(!function(&text, "__flip").contains("__flip"));
    let packed = function(&text, "__packed");
    assert!(packed.contains("__point") && packed.contains("__wrap"), "{packed}");
    assert_eq!(compile_and_run(&dir.0, "main.qed", BuildOptions::default()), (0, "true 42\n".into()));
}

fn check_modes(name: &str, source: &str, expected: &str) -> String {
    let dir = TestDir(temp_test_dir(name));
    fs::write(dir.0.join("main.qed"), source).unwrap();
    for enabled in [false, true] {
        let opts = BuildOptions {
            opt: OptConfig { enabled },
            ..Default::default()
        };
        let (code, output) = compile_and_run(&dir.0, "main.qed", opts);
        assert_eq!((code, output.as_str()), (0, expected), "opt={enabled}");
    }
    asm(&dir.0.join("main.qed"), Target::Arm64Macos, true)
}

#[test]
fn arm64_compound_loop_guards_keep_short_circuit_and_continue() {
    let text = check_modes("arm64_guards", r#"
fn log(n: int) -> bool {
    println(n);
    return n > 0;
}
fn loops(x: float, y: float, n: int) -> int {
    let i = 0;
    let sum = 0;
    while i < n && x*x + y*y <= 4.0 {
        i += 1;
        if i == 2 { continue; }
        sum += i;
    }
    for (let j = 0; j < 2 || j < n; j += 1) {
        if j == 1 { continue; }
        sum += 10;
    }
    return sum;
}
fn main() -> int {
    if !(log(-1) && log(2)) && (log(3) || log(4)) { println(5); }
    if (log(6) && log(-7)) || log(8) { println(9); }
    let i = 0;
    while i < 2 && log(i + 10) { i += 1; }
    println(loops(1.0, 1.0, 3), loops(2.0, 1.0, 3), loops(0.0, 0.0, 0));
    return 0;
}
"#, "-1\n3\n5\n6\n-7\n8\n9\n10\n11\n24 20 10\n");
    let loops = function(&text, "__loops");
    assert!(loops.contains("Lwhile_body_") && loops.contains("Lfor_body_"), "{loops}");
    assert!(loops.contains("fcmp ") && !loops.contains("cset "), "{loops}");
    assert!(!loops.contains("b Lwhile_start_"), "{loops}");
}

#[test]
fn arm64_float_scratch_survives_nesting_and_calls() {
    let text = check_modes("arm64_float_scratch", r#"
fn diff(a: float, b: float, c: float, d: float) -> float {
    return a*b - c*d;
}
fn deep(a: float, b: float, c: float, d: float) -> float {
    return (a*b + c*d) - ((a*b - c*d) * (a*d + b*c));
}
fn sum(a: float, b: float, c: float) -> float { return a + b + c; }
fn across_call(a: float, b: float, f: fn(float, float, float) -> float) -> float {
    return a*b - f(1.0, 2.0, 17.0);
}
fn compare(a: float, b: float, c: float, d: float) -> int {
    if a*b < c*d { return 1; }
    return 0;
}
fn main() -> int {
    println(diff(2.0, 3.0, 4.0, 5.0), deep(2.0, 3.0, 4.0, 5.0));
    println(across_call(2.0, 3.0, sum), compare(2.0, 3.0, 4.0, 5.0));
    return 0;
}
"#, "-14 334\n-14 1\n");
    for name in ["__diff", "__compare"] {
        let body = function(&text, name);
        assert!(!body.contains("[sp") && !body.contains("cset "), "{body}");
    }
    let across_call = function(&text, "__across_call");
    assert!(across_call.contains("blr ") && across_call.contains("str d0, [sp"), "{across_call}");
}

#[test]
fn arm64_mandelbrot_reuses_guard_products_and_loop_literals() {
    let entry = Path::new("examples/mandelbrot/main.qed");
    let text = asm(entry, Target::Arm64Macos, true);
    let body = function(&text, "_main");
    let inner = body.split_once("\nLwhile_body_").unwrap().1
        .split_once("\nLwhile_end_").unwrap().0;
    // Two squares in the guard and two multiplies to update the imaginary part.
    assert_eq!(inner.matches("fmul ").count(), 4, "{inner}");
    assert!(!inner.contains("[sp") && !inner.contains("cset "), "{inner}");
    let loops = body.split_once("\nLfor_body_").unwrap().1;
    for imm in ["#2.0", "#4.0", "#16505"] {
        assert!(!loops.contains(imm), "{imm} still loaded in loop\n{body}");
    }
    let dir = TestDir(temp_test_dir("mandelbrot"));
    let exe = bin_path(&dir.0, "mandel");
    qed::compile_to_binary(entry, &exe, &BuildOptions::default()).unwrap();
    let output = Command::new(exe).output().unwrap();
    assert!(output.status.success());
    assert_eq!(String::from_utf8_lossy(&output.stdout).trim(), "34065565");
}

#[test]
fn arm64_guard_products_expire_on_write_and_short_circuit() {
    check_modes("loop_products", r#"
fn changed(a: float, b: float, n: int) -> float {
    let i = 0;
    let total = 0.0;
    while i < n && a*a + b*b < 100.0 {
        let before = a*a - b*b;
        a += 1.0;
        total += before + (a*a + b*b);
        i += 1;
    }
    return total;
}
fn skipped(x: float) -> float {
    let i = 0;
    let total = 0.0;
    while (i == 0 || x*x < 4.0) && i < 2 {
        total += x*x;
        i += 1;
    }
    return total;
}
fn main() -> int {
    println(changed(1.0, 2.0, 3), changed(1.0, 2.0, 0), skipped(3.0), skipped(1.0));
    return 0;
}
"#, "43 0 9 2\n");
}

#[test]
fn sieve_indices_are_proven_in_while_and_range_loops() {
    let source = fs::read_to_string("examples/sieve/main.qed").unwrap();
    let range = source
        .replace("\r\n", "\n")
        .replace("let p = 2;\n    while p < n", "for p in 2..n")
        .replace("p += 1;", "");
    assert!(range.contains("for p in 2..n"));
    for (name, program) in [("sieve_while", source), ("sieve_range", range)] {
        assert_eq!(run_strict_qed(name, &program), "0 25 78498\n");
    }
}

#[test]
fn induction_keeps_checks_for_wraparound_and_unstable_steps() {
    let dir = TestDir(temp_test_dir("unsafe_stride"));
    let entry = dir.0.join("main.qed");
    let template = r#"
fn mark(p: int) {
    let flags = make bool[2];
    let stride = 1;
    let n = 2;
    let i = START;
    while i < n {
        flags[i] = true;
        STEP
    }
}
fn main() -> int {
    mark(3037000500);
    return 0;
}
"#;
    for (start, step) in [
        ("1", "i += 9223372036854775807;"),
        ("p * p", "i += 1;"),
        ("-1", "i += 1;"),
        ("0", "stride = -1; i += stride;"),
        ("0", "if i == 0 { i = -1; continue; } i += 1;"),
        ("0", "n = 9223372036854775807; i += 9223372036854775806;"),
    ] {
        let src = template.replace("START", start).replace("STEP", step);
        fs::write(&entry, &src).unwrap();
        let err = qed::verify_file(&entry, VerifyMode::Strict, true).unwrap_err();
        assert_eq!(err.code, "E0405", "{src}");
        let (code, output, err) = compile_and_watch(&dir.0, "main.qed", BuildOptions::default());
        assert_eq!(code, 1, "{src}");
        assert!(output.is_empty() && err.contains("array index out of bounds"), "{src}\n{output}{err}");
    }
}

#[test]
fn threaded_matches_keep_tag_values_order_and_effects() {
    let text = check_modes("thread_tags", r#"
enum Kind { First, Second, Last }
fn choose(i: int) -> Kind {
    if i == 17 { return Kind.First; }
    if i == 23 { return Kind.Second; }
    return Kind.Last;
}
fn route(i: int) -> int {
    let k = choose(i);
    match k {
        Kind.Second => { return 300; }
        Kind.Last => { return 400; }
        Kind.First => { return 500; }
    }
}
fn probe(i: int) -> bool {
    println(i);
    return i > 0;
}
fn live(i: int) {
    let k = Kind.Last;
    if probe(i) { k = Kind.First; } else { k = Kind.Second; }
    match k {
        Kind.First => { println(7); }
        Kind.Second => { println(8); }
        Kind.Last => { println(9); }
    }
    println(k == Kind.First);
}
fn main() -> int {
    println(route(17), route(23), route(42));
    live(1);
    live(-1);
    return 0;
}
"#, "500 300 400\n1\n7\ntrue\n-1\n8\nfalse\n");
    let route = function(&text, "__route");
    assert_eq!(route.matches("cmp ").count(), 2, "{route}");
    assert!(!route.contains("cbnz ") && !route.contains("cbz "), "{route}");
}

#[path = "counters.rs"]
mod counters;
#[path = "float_block.rs"]
mod float_block;
#[path = "bool_slice.rs"]
mod bool_slice;
#[path = "simd_bytes.rs"]
mod simd_bytes;
#[path = "reductions.rs"]
mod reductions;
#[path = "mixed_regs.rs"]
mod mixed_regs;
#[path = "licm.rs"]
mod licm;
#[path = "promote.rs"]
mod promote;
#[path = "global_opt.rs"]
mod global_opt;
#[path = "checked_inline.rs"]
mod checked_inline;
