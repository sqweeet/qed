use super::*;

#[test]
fn float_schedule_reuses_products_without_stale_versions_or_copies() {
    let text = check_modes("float_schedule", r#"
fn arithmetic(a: float, b: float, c: float) -> float {
    let x = a*b + c;
    let y = a*b - c;
    a = x + y;
    let z = a*b + c;
    return z - x;
}
fn recurrence(a: float, b: float, n: int) -> float {
    for i in 0..n {
        let t = a*a - b*b;
        b = a*b + b;
        a = t;
    }
    return a - b;
}
fn main() -> int {
    println(arithmetic(2.0, 3.0, 4.0));
    println(recurrence(3.0, 2.0, 0), recurrence(3.0, 2.0, 1), recurrence(3.0, 2.0, 2));
    return 0;
}
"#, "30\n1 -3 -87\n");
    let body = function(&text, "__arithmetic");
    assert_eq!(body.matches("fmul ").count(), 2, "{body}");
    let mandel = asm(Path::new("examples/mandelbrot/main.qed"), Target::Arm64Macos, true);
    let inner = mandel.split_once("\nLwhile_body_").unwrap().1
        .split_once("\nLwhile_cond_").unwrap().0;
    assert!(!inner.contains("fmov ") && !inner.contains("[sp"), "{inner}");
}

#[test]
fn float_schedule_preserves_swap_old_values_and_call_order() {
    check_modes("float_dependencies", r#"
fn log(x: float) -> float {
    println(x);
    return x;
}
fn update(a: float, b: float, c: float) {
    let orig = a;
    a = b;
    b = orig;
    let old = a*b - c;
    let copy = old;
    a = (a*a + b*b) * (c*c - b*a);
    b = log(old) + log(a);
    println(a, b, copy, c);
}
fn main() -> int {
    update(2.0, 3.0, 4.0);
    return 0;
}
"#, "2\n130\n130 132 2 4\n");
}
