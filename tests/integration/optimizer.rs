use super::*;

fn asm(entry: &Path, target: Target, enabled: bool) -> String {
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
    fs::write(&input, "a b\nc\t\rd\n").unwrap();
    qed::compile_to_binary(entry, &exe, &BuildOptions::default()).unwrap();
    let output = Command::new(exe).arg(input).output().unwrap();
    assert!(output.status.success());
    assert_eq!(String::from_utf8_lossy(&output.stdout).trim(), "lines: 2 words: 4 bytes: 9 checksum: 15");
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
