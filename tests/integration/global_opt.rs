use super::*;

#[test]
fn value_numbers_reuse_subexpressions_without_stale_bindings() {
    let source = r#"
fn channels(a: int[], b: int[], x: int, y: int) {
    a[0] = ((x * x + y * y) >> 5) + x;
    b[0] = ((y * y + x * x) >> 5) - y;
}
fn reuse(x: int, y: int) -> int {
    let p = x * y;
    let a = p + y * x;
    p = 11;
    let b = x * y + p;
    x += 1;
    let c = x * y + b;
    if y > 4 { x += 10; }
    return x * y + a + c;
}
fn narrow(x: int, y: int) -> int {
    let a = (x as u8) * (y as u8);
    return (a as int) + x * y;
}
fn main() -> int {
    let a = make int[1];
    let b = make int[1];
    channels(a, b, 12, 16);
    println(a[0], b[0], reuse(3, 7), reuse(3, 2), narrow(250, 9));
    channels(a, a, 16, 12);
    println(a[0]);
    return 0;
}
"#;
    let dir = TestDir(temp_test_dir("numbering"));
    let entry = dir.0.join("main.qed");
    fs::write(&entry, source).unwrap();
    for enabled in [true, false] {
        let opts = BuildOptions { opt: OptConfig { enabled }, ..Default::default() };
        let result = compile_and_run(&dir.0, "main.qed", opts);
        assert_eq!(result, (0, "24 -4 200 45 2452\n0\n".into()), "opt={enabled}");
        for target in [Target::Arm64Macos, Target::X86_64Linux, Target::X86_64Windows] {
            let text = asm(&entry, target, enabled);
            let code = function(&text, "__channels");
            let mul = if target == Target::Arm64Macos { "mul " } else { "imul " };
            assert_eq!(code.matches(mul).count(), if enabled { 2 } else { 4 }, "{code}");
        }
    }
}

#[test]
fn callback_inlining_respects_selection_and_evaluation_order() {
    let text = check_modes("callback_inline", r#"
fn inc(n: int) -> int { return n + 1; }
fn dec(n: int) -> int { return n - 1; }
fn apply(p: fn(int) -> int, x: int) -> int { return p(x); }
fn known(n: int) -> int {
    let a = inc;
    return apply(a, n);
}
fn changing(x: int, flip: bool) -> int {
    let p = inc;
    if flip { p = dec; }
    let result = p(x);
    for i in 0..4 {
        result += p(i);
        if i == 1 { p = dec; }
    }
    return result;
}
fn arg() -> int {
    println(22);
    return 4;
}
struct Dispatch { f: fn(int) -> int }
fn replace(h: *Dispatch) -> int {
    h.f = dec;
    return arg();
}
fn main() -> int {
    println(known(10), changing(10, true), changing(10, false));
    let h = new Dispatch { f: inc };
    println(h.f(replace(h)), h.f(4));
    let show = arg;
    println(10, show());
    return 0;
}
"#, "11 11 17\n22\n5 3\n22\n10 4\n");
    let known = function(&text, "__known");
    assert!(!known.contains("blr ") && !known.contains("bl "), "{known}");
    let dynamic = function(&text, "__changing");
    assert!(dynamic.contains("blr "), "{dynamic}");
}

#[test]
fn loop_temporaries_use_volatile_registers_without_crossing_calls() {
    let text = check_modes("local_registers", r#"
fn total(a: int[], k: int, scale: float) -> int {
    let keep = k * 13;
    println(keep, scale);
    let acc = 0;
    let x = 0.0;
    for i in 0..k {
        let t = a[i] + i;
        acc += t * t;
        x = x + (t as float) * scale;
    }
    println(acc, x);
    return keep + acc + (x as int);
}
fn main() -> int {
    let a = [10, 20, 30, 40];
    let answer = total(a, 3, 0.5);
    println(answer);
    return 0;
}
"#, "39 0.5\n1565 31.5\n1635\n");
    let body = function(&text, "__total");
    let (_, loop_body) = body.split_once("Lfor_body_").unwrap();
    let (hot, _) = loop_body.split_once("Lfor_step_").unwrap();
    assert!(hot.contains("x12") && hot.contains("Lbnd_ok_"), "{body}");
}

#[test]
fn checked_slice_indices_reuse_only_dominating_checks() {
    let text = check_modes("recheck_index", r#"
fn mix(a: int[], b: int[], i: int) -> int {
    a[i] = 2;
    b[i] = 3;
    return a[i] * 10 + b[i];
}
fn main() -> int {
    let a = [1, 2];
    let b = [3, 4];
    println(mix(a, b, 1), mix(a, a, 1));
    return 0;
}
"#, "23 33\n");
    let body = function(&text, "__mix");
    assert_eq!(body.matches("b.lo Lbnd_ok_").count(), 2, "{body}");

    for (name, body) in [
        ("different_index", "a[i] = 9; i += 1; return a[i];"),
        ("different_slice", "a[i] = 9; return b[i];"),
        ("conditional", "if i == 0 { b[i] = 9; } return b[i];"),
        ("next_iteration", "while i < 2 { a[i] = 9; i += 1; } return a[i];"),
    ] {
        let dir = TestDir(temp_test_dir(name));
        let source = format!(r#"
fn fail(a: int[], b: int[], i: int) -> int {{ {body} }}
fn main() -> int {{
    let a = [0, 0];
    let b = [1];
    println(fail(a, b, 1));
    return 0;
}}
"#);
        fs::write(dir.0.join("main.qed"), source).unwrap();
        for enabled in [true, false] {
            let opts = BuildOptions { opt: OptConfig { enabled }, ..Default::default() };
            let (code, output, err) = compile_and_watch(&dir.0, "main.qed", opts);
            assert_eq!(code, 1, "{name}: {output}");
            assert!(output.is_empty() && err.contains("array index out of bounds"), "{name}: {output}{err}");
        }
    }
}
