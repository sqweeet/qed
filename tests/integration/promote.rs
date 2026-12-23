use super::*;

// Limit the assertion to the rotated ARM64 loop. The prologue, preheader
// and exit are expected to access memory.
fn loop_touches_fields(text: &str, label: &str, kind: &str) -> bool {
    let body = function(text, label);
    let (_, loop_start) = body.split_once(&format!("\nL{kind}_body_")).unwrap_or_else(|| panic!("{body}"));
    let (hot, _) = loop_start.split_once(&format!("\nL{kind}_end_")).unwrap_or_else(|| panic!("{body}"));
    hot.lines().any(|line| line.contains("[x") && !line.contains("[x29,"))
}

#[test]
fn promoted_fields_survive_continue_break_and_conditional_updates() {
    let text = check_modes("promote_particle", r#"
struct Body { x: int, y: int, vx: int, vy: int }
fn step(p: *Body, n: int) -> int {
    let path = 0;
    for i in 0..n {
        p.x += p.vx;
        p.y += p.vy;
        if p.x < -3 || p.x > 6 { p.vx = -p.vx; }
        if p.y < 0 || p.y > 11 { p.vy = -p.vy; }
        if i == 3 { continue; }
        if i == 7 { break; }
        path += p.x * p.x + p.y * p.y;
    }
    return path;
}
fn main() -> int {
    let p = new Body { x: 1, y: 3, vx: 3, vy: 2 };
    let alias = p;
    let path = step(p, 20);
    println(path, alias.x, alias.y, alias.vx, alias.vy);
    return 0;
}
"#, "640 1 7 3 -2\n");
    assert!(!loop_touches_fields(&text, "__step", "for"), "{text}");
}

#[test]
fn field_loads_preserve_zero_trip_and_short_circuit_paths() {
    let text = check_modes("promote_empty", r#"
struct Point { x: int, y: int }
fn update(p: *Point, n: int, i: int) -> int {
    for (i += 1; i < n; i += 1) {
        p.x += i;
    }
    let j = 0;
    while j < n {
        p.y += j;
        j += 1;
        if j == 3 { break; }
    }
    return i;
}
fn skip(p: *Point, n: int, flag: bool) {
    for i in 0..n {
        let done = flag || p.x > 0;
        if done { continue; }
        p.x += 1;
    }
}
fn main() -> int {
    let empty: *Point = null;
    println(update(empty, -3, 2));
    skip(empty, 4, true);
    let p = new Point { x: 12, y: 8 };
    let i = update(p, 6, 2);
    println(i, p.x, p.y);
    return 0;
}
"#, "3\n6 24 11\n");
    for kind in ["for", "while"] {
        assert!(!loop_touches_fields(&text, "__update", kind), "{text}");
    }
    assert!(loop_touches_fields(&text, "__skip", "for"), "{text}");
}

#[test]
fn promotion_rejects_aliases_effects_early_returns_and_store_first_fields() {
    let text = check_modes("promote_reject", r#"
struct Cell { x: int }
fn shared(p: *Cell, q: *Cell, n: int) {
    for i in 0..n {
        p.x += 1;
        q.x += p.x;
    }
}
fn early(p: *Cell, n: int) {
    for i in 0..n {
        p.x += 1;
        if i == 2 { return; }
    }
}
fn rebind(p: *Cell, q: *Cell, n: int) {
    for i in 0..n {
        p.x += 1;
        p = q;
    }
}
fn observe(p: *Cell, n: int) {
    for i in 0..n {
        p.x += 1;
        println(p.x);
    }
}
fn divide(p: *Cell, n: int, d: int) {
    for i in 0..n {
        p.x += 1;
        p.x = p.x / d;
    }
}
fn overwrite(p: *Cell, n: int) {
    for i in 0..n {
        p.x = i;
        p.x += 4;
    }
}
fn guarded(p: *Cell, n: int) {
    for i in 0..n invariant i >= 0 {
        p.x += 1;
    }
}
fn main() -> int {
    let p = new Cell { x: 1 };
    let q = new Cell { x: 2 };
    shared(p, p, 3);
    early(p, 8);
    rebind(p, q, 4);
    observe(p, 2);
    divide(p, 2, 2);
    println(p.x, q.x);
    overwrite(q, 4);
    guarded(p, 3);
    println(p.x, q.x);
    return 0;
}
"#, "27\n28\n7 5\n10 7\n");
    for label in ["__shared", "__early", "__rebind", "__observe", "__divide", "__overwrite", "__guarded"] {
        assert!(loop_touches_fields(&text, label, "for"), "{}", function(&text, label));
    }
}
