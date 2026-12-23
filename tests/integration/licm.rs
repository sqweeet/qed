use super::*;

#[test]
fn scalar_arithmetic_moves_outside_for_and_while_on_every_target() {
    let dir = TestDir(temp_test_dir("licm_arithmetic"));
    let entry = dir.0.join("main.qed");
    fs::write(&entry, r#"
fn kernel(n: int, a: int, b: int, c: int) -> int {
    let total = 0;
    for (let i = 0; i < n; i += 1) {
        total += (a * b + b * c + c * a) ^ i;
    }
    return total;
}
fn stable(n: int, a: float, b: float, c: float) -> float {
    let total = 0.0;
    let i = 0;
    while i < n {
        total = total + (a * b + b * c + c * a);
        i += 1;
    }
    return total;
}
fn main(argc: int, argv: *str) -> int {
    let a = argc + 1;
    let b = argc + 2;
    let c = argc + 4;
    println(kernel(6, a, b, c), stable(8, a as float, b as float, c as float));
    return 0;
}
"#).unwrap();

    for target in [Target::Arm64Macos, Target::X86_64Linux, Target::X86_64Windows] {
        let (mul, fmul) = match target {
            Target::Arm64Macos => ("mul ", "fmul "),
            _ => ("imul ", "mulsd "),
        };
        let text = asm(&entry, target, true);
        for (name, label, op) in [
            ("__kernel", "Lfor_body_", mul),
            ("__stable", "Lwhile_body_", fmul),
        ] {
            let code = function(&text, name);
            let (before, body) = code.split_once(label).unwrap();
            assert!(before.contains(op) && !body.contains(op), "{target:?} {code}");
        }
    }
    for enabled in [false, true] {
        for safe in [false, true] {
            let opts = BuildOptions {
                opt: OptConfig { enabled },
                protect: ProtectConfig { enabled: safe, seed: Some(1337) },
                ..Default::default()
            };
            let actual = compile_and_run(&dir.0, "main.qed", opts);
            assert_eq!(actual, (0, "171 248\n".into()), "opt={enabled} safe={safe}");
        }
    }
}

#[test]
fn licm_preserves_loop_carried_values_continues_and_zero_trips() {
    check_modes("licm_paths", r#"
fn changed(n: int, x: int) -> int {
    let seen = 71;
    for (let i = 0; i < n; i += 1) {
        if i == 1 { x += 3; continue; }
        seen = x * x + x + i;
    }
    return seen;
}
fn rows(n: int, a: int, b: int) -> int {
    let s = 0;
    for (let y = 0; y < n; y += 1) {
        for (let x = 0; x < n; x += 1) {
            if x == 1 { continue; }
            s += y * a + b + x;
        }
    }
    return s;
}
fn once(n: int, k: int) -> int {
    let old = 99;
    while n > 0 {
        n -= 1;
        if n == 2 { continue; }
        old = k * k + k;
    }
    return old;
}
fn skip(n: int, z: int, a: int[]) -> int {
    let acc = 0;
    for (let i = 0; i < n; i += 1) {
        acc += (78 / z + z) * z + a[0] * z + 7;
    }
    return acc;
}
fn main(argc: int, argv: *str) -> int {
    let a = make int[0];
    let n = argc - 1;
    println(changed(4, 2), rows(3, 2, 5), once(n, argc), once(3, 2));
    println(skip(n, n, a));
    return 0;
}
"#, "33 48 99 6\n0\n");
}

#[test]
fn licm_shares_row_offsets_but_keeps_each_checked_access() {
    let dir = TestDir(temp_test_dir("licm_slices"));
    let entry = dir.0.join("main.qed");
    fs::write(&entry, r#"
fn fill(a: int[], b: int[], width: int, row: int) {
    for (let i = 0; i < width; i += 1) {
        let v = a[row * width + i];
        b[row * width + i] = v + (row * row + width);
    }
}
fn alias(a: int[], b: int[], n: int) {
    for i in 0..n {
        b[0] = a[0] * a[0] + n;
    }
}
fn main(argc: int, argv: *str) -> int {
    let a = [0, 1, 2, 3, 4, 5];
    let b = make int[6];
    let empty = make int[0];
    if argc == 2 { fill(empty, b, 3, 1); }
    if argc == 3 { fill(a, empty, 3, 1); }
    fill(a, b, 3, 1);
    alias(b, b, 3);
    println(b[0], b[3], b[4], b[5]);
    return 0;
}
"#).unwrap();
    let exe = bin_path(&dir.0, "matrix");
    for enabled in [false, true] {
        let opts = BuildOptions { opt: OptConfig { enabled }, ..Default::default() };
        qed::compile_to_binary(&entry, &exe, &opts).unwrap();
        let out = Command::new(&exe).output().unwrap();
        assert!(out.status.success(), "{out:?}");
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "147 7 8 9");
        for args in [&["read"][..], &["write", "past"][..]] {
            let out = Command::new(&exe).args(args).output().unwrap();
            assert_eq!(out.status.code(), Some(1), "{out:?}");
            assert!(String::from_utf8_lossy(&out.stdout).contains("array index out of bounds"), "{out:?}");
        }
    }
    let text = asm(&entry, Target::Arm64Macos, true);
    let fill = function(&text, "__fill");
    let (before, body) = fill.split_once("Lfor_body_").unwrap();
    assert_eq!(before.matches("mul ").count(), 2, "{fill}");
    assert!(!body.contains("mul "), "{fill}");
}
