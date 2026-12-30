//! Ordinary loops and index arithmetic that need no hand-written invariant,
//! and claims next to them that are off by one and must stay unproven.
use super::prover_audit::{proves, refuses, runs, traps, verify};
use super::*;

/// `tests/patterns` is what people write first. Fewer proofs are a regression.
#[test]
fn common_patterns_are_proven_without_invariants() {
    for (name, proven, runtime) in
        [("grids", 33, 0), ("pointers", 40, 0), ("rings", 40, 0), ("search", 24, 0), ("text", 37, 2)]
    {
        let source = fs::read_to_string(format!("tests/patterns/{name}.qed")).unwrap();
        let report = verify(&source, VerifyMode::Hybrid).unwrap_or_else(|e| panic!("{name}: {e}"));
        let text = report.format_text(name);
        assert_eq!((report.proven_count(), report.runtime_count()), (proven, runtime), "{name}:\n{text}");
    }
}

#[test]
fn counters_are_related_to_each_other() {
    proves("infer_partition", r#"
fn partition(a: int[]) -> int
    requires a.len > 0
    ensures result >= 0 && result < a.len
{
    let pivot = a[a.len - 1];
    let store = 0;
    for i in 0..a.len - 1 {
        if a[i] < pivot {
            let t = a[i];
            a[i] = a[store];
            a[store] = t;
            store += 1;
        }
    }
    let t = a[store];
    a[store] = a[a.len - 1];
    a[a.len - 1] = t;
    return store;
}
fn main() { let a = [5, 1, 9, 3, 4]; println(partition(a), a); }
"#, "2 [1, 3, 4, 5, 9]\n");
    proves("infer_continue", r#"
fn odd(a: int[], out: int[]) -> int
    requires out.len == a.len
    ensures result >= 0 && result <= a.len
{
    let n = 0;
    let i = 0;
    while i < a.len {
        let x = a[i];
        i += 1;
        if x % 2 == 0 { continue; }
        out[n] = x;
        n += 1;
    }
    return n;
}
fn main() { let out = make int[4]; println(odd([1, 2, 3, 5], out), out); }
"#, "3 [1, 3, 5, 0]\n");
    proves("infer_guarded_sum", r#"
fn f(a: int[]) -> int
    ensures result >= 0
{
    let sum = 0;
    let i = 0;
    while i < a.len {
        if sum < 100 { sum += i; }
        i += 1;
    }
    return sum;
}
fn main() { println(f(make int[5])); }
"#, "10\n");
    proves("infer_nested", r#"
fn sort(a: int[]) {
    let i = 1;
    while i < a.len {
        let x = a[i];
        let j = i;
        while j > 0 {
            if a[j - 1] <= x { break; }
            a[j] = a[j - 1];
            j -= 1;
        }
        a[j] = x;
        i += 1;
    }
}
fn main() { let a = [3, 1, 2, 0]; sort(a); println(a); }
"#, "[0, 1, 2, 3]\n");
}

#[test]
fn a_guess_that_one_way_through_the_loop_breaks_is_not_used() {
    // The counter passes the other one on the last way only.
    refuses("infer_late", "E0401", r#"
fn f(a: int[]) -> int ensures result <= a.len {
    let n = 0;
    let i = 0;
    while i < a.len {
        if a[i] == 1 { n += 1; }
        if a[i] == 2 { n += 2; }
        i += 1;
    }
    return n;
}
fn main() { println(f([2, 2])); }
"#);
    refuses("infer_continue_past", "E0401", r#"
fn f(a: int[]) -> int ensures result <= a.len {
    let n = 0;
    for i in 0..a.len {
        n += 1;
        if a[i] == 7 { n += 1; continue; }
    }
    return n;
}
fn main() { println(f([1, 2])); }
"#);
    // Only the way out through `break` has the value 9. The loop inside is
    // over by then: it once took the `break` for its own.
    traps("infer_break", r#"
fn f(n: int) -> int ensures result <= 5 {
    let i = 0;
    let k = 0;
    while i < 5 {
        let j = 0;
        while j < 3 { j += 1; }
        i += 1;
        if n == i { k = 9; break; }
        if n == i + 1 { k = i; continue; }
    }
    return k;
}
fn main() { println(f(7)); println(f(3)); }
"#, "0\n");
    // A limit that the body moves bounds nothing.
    traps("infer_moving_limit", r#"
fn f(a: int[], n: int) -> int requires n == a.len {
    let end = n;
    let i = 0;
    let sum = 0;
    while i < end {
        sum += a[i];
        if a[i] == 0 { end = n + 1; }
        i += 1;
    }
    return sum;
}
fn main() { println(f([1, 2], 2)); println(f([1, 0], 2)); }
"#, "3\n");
    // A counter that wraps around does not stay above its first value.
    refuses("infer_wrap", "E0400", r#"
fn f(go: int[]) {
    let n = 1;
    for x in go { n = n * 2; }
    prove(n > 0);
}
fn main() { f(make int[64]); }
"#);
}

#[test]
fn products_and_quotients_of_unknowns_have_bounds() {
    proves("product_grid", r#"
struct Grid { w: int; h: int; cells: int[]; }
fn cell(g: *Grid, x: int, y: int) -> int
    requires g.w <= 1000 && g.h <= 1000 && g.cells.len == g.w * g.h
    requires x >= 0 && x < g.w && y >= 0 && y < g.h
{
    return g.cells[y * g.w + x];
}
fn main() {
    let g = new Grid { w: 3, h: 2, cells: [1, 2, 3, 4, 5, 6] };
    println(cell(g, 2, 1));
    free(g);
}
"#, "6\n");
    proves("quotient_unknown", r#"
fn split(n: int, parts: int) -> int
    requires n >= 0 && parts > 0
    ensures result >= 0 && result <= n
{
    let q = n / parts;
    let r = n % parts;
    prove(r >= 0 && r < parts);
    prove(q * parts + r == n);
    return q;
}
fn main() { println(split(17, 5)); }
"#, "3\n");
    proves("mask", r#"
fn slot(table: int[], hash: int) -> int
    requires table.len == 16
{
    return table[hash & 15];
}
fn main() { let t = make int[16]; t[15] = 8; println(slot(t, 0 - 1)); }
"#, "8\n");
}

#[test]
fn products_and_quotients_do_not_prove_too_much() {
    // Off by one row, and a product that wraps around to a small length.
    refuses("product_row", "E0405", r#"
fn cell(a: int[], w: int, h: int, x: int, y: int) -> int
    requires w >= 0 && h >= 0 && w <= 1000 && h <= 1000 && a.len == w * h
    requires x >= 0 && x <= w && y >= 0 && y < h
{ return a[y * w + x]; }
fn main() { println(cell([1, 2], 2, 1, 1, 0)); }
"#);
    refuses("product_wrap", "E0400", r#"
fn f(a: int, b: int) requires a > 0 && b > 0 { prove(a * b > 0); }
fn main() { f(4294967296, 4294967296); }
"#);
    // The remainder has the sign of the dividend, a mask that of both sides.
    refuses("remainder_sign", "E0400", r#"
fn f(a: int, b: int) requires b > 0 { prove(a % b >= 0); }
fn main() { f(0 - 3, 2); }
"#);
    refuses("mask_sign", "E0400", r#"
fn f(a: int, b: int) { prove((a & b) >= 0); }
fn main() { f(0 - 3, 0 - 2); }
"#);
    refuses("quotient_bound", "E0400", r#"
fn f(a: int, b: int) requires a > 0 && b > 0 { prove(a / b < a); }
fn main() { f(3, 1); }
"#);
    runs("quotient_edges", r#"
fn show(a: int, b: int) requires b != 0 { println(a / b, a % b); }
fn main() { show(0 - 7, 2); show(7, 0 - 2); show(-9223372036854775807 - 1, 0 - 1); }
"#, "-3 -1\n-3 1\n-9223372036854775808 0\n");
}

#[test]
fn conditions_at_a_break_hold_after_the_loop() {
    proves("break_facts", r#"
fn first(a: int[]) -> int {
    while true { if a.len > 0 { break; } return 0; }
    return a[0];
}
fn find(a: int[], x: int) -> int {
    let i = 0;
    let at = -1;
    while i < a.len {
        if a[i] == x { at = i; break; }
        i += 1;
    }
    if at >= 0 { return a[at] + a[i]; }
    prove(i == a.len);
    return i;
}
fn main() {
    let a = make int[4];
    a[2] = 5;
    println(first(a) + find(a, 5));
    println(find(a, 9));
}
"#, "10\n4\n");
    // Each way out counts, not only the last one.
    refuses("break_other", "E0400", r#"
fn clamp(n: int) -> int {
    let k = n;
    while true {
        if k < 0 { k = 0; break; }
        if k > 50 { k = 50; break; }
        k += 9;
    }
    prove(k == 0 || k == 50);
    prove(k == 0);
    return k;
}
fn main() { println(clamp(1)); }
"#);
}
