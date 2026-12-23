use super::*;

#[test]
fn arm64_reduces_exact_chunks_and_tails_with_wrapping() {
    let mut expected = String::new();
    // Skip element zero. The remaining length covers empty, exact and
    // partial chunks twice over for both 4-int and 32-byte iterations.
    for n in 0..70i64 {
        let mut bytes = -7i64;
        let mut sum = 19i64;
        let mut diff = -3i64;
        for i in 1..n {
            bytes += (i + 200) as u8 as i64;
            let item = if i % 3 == 0 { -i } else { i64::MAX - i };
            sum = sum.wrapping_add(item);
            diff = diff.wrapping_sub(item);
        }
        expected.push_str(&format!("{bytes} {sum} {diff}\n"));
    }
    expected.push_str(&format!("{}\n", 65538 * 255));

    let text = check_modes("arm64_reduce", r#"
fn sum_bytes(a: u8[], acc: int) -> int {
    for i in 1..a.len { acc += a[i] as int; }
    return acc;
}
fn sum_ints(a: int[], acc: int) -> int {
    for i in 1..a.len { acc = a[i] + acc; }
    return acc;
}
fn diff(a: int[], acc: int) -> int {
    let i = 1;
    while i < a.len
        invariant i >= 0
    {
        acc -= a[i];
        i += 1;
    }
    return acc;
}
fn main() -> int {
    for n in 0..70 {
        let b = make u8[n];
        let a = make int[n];
        for i in 0..n {
            b[i] = (i + 200) as u8;
            if i % 3 == 0 { a[i] = -i; }
            else { a[i] = 9223372036854775807 - i; }
        }
        println(sum_bytes(b, -7), sum_ints(a, 19), diff(a, -3));
    }
    let bytes = make u8[65539];
    for i in 0..bytes.len { bytes[i] = 255 as u8; }
    println(sum_bytes(bytes, 0));
    return 0;
}
"#, &expected);
    let bytes = function(&text, "__sum_bytes");
    assert!(bytes.contains("uadalp v0.2d"), "{bytes}");
    for name in ["__sum_ints", "__diff"] {
        let body = function(&text, name);
        assert!(body.contains("addp d0, v0.2d"), "{body}");
    }
}

#[test]
fn arm64_reductions_preserve_checks_order_and_side_effects() {
    let text = check_modes("arm64_reduce_scalar", r#"
fn checked(a: int[], n: int) -> int {
    let s = 0;
    for i in 0..n { s += a[i]; }
    return s;
}
fn reversed(a: int[]) -> int {
    let s = 0;
    for i in 0..a.len { s = a[i] - s; }
    return s;
}
fn stride(a: int[]) -> int
    requires a.len == 16
{
    let s = 0;
    for (let i = 0; i < a.len; i += 2)
        invariant i >= 0
    { s += a[i]; }
    return s;
}
fn shrinking(a: int[]) -> int {
    let s = a.len;
    for (let i = 0; i < s; i += 1) { s -= a[i]; }
    return s;
}
fn two_updates(a: int[]) -> int {
    let s = 0;
    for i in 0..a.len {
        s += a[i];
        a[i] = s;
    }
    return s;
}
fn main() -> int {
    let a = make int[16];
    for i in 0..a.len { a[i] = i; }
    println(checked(a, 8), reversed(a), stride(a), shrinking(a), two_updates(a), a[14]);
    return 0;
}
"#, "28 8 56 1 120 105\n");
    for name in ["__checked", "__reversed", "__stride", "__shrinking", "__two_updates"] {
        let body = function(&text, name);
        assert!(!body.contains("addp d0"), "{body}");
    }
}
