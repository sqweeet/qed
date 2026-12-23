use super::*;

#[test]
fn scalar_registers_survive_aggregate_copies_and_shifted_sret_arguments() {
    // The final Point arrives in r9 (Win64, SysV) or x7 (ARM64) only when
    // the allocator accounts for the hidden first argument of shift3/5/7.
    let source = r#"
struct Point { x: int, y: int }
enum Item { None, Some(Point) }
fn shift3(a: int, b: int, p: Point) -> Point {
    let q = p;
    q.x += a;
    q.y -= b;
    return q;
}
fn shift5(a: int, b: int, c: int, d: int, p: Point) -> Point {
    p.x += a * 2 + b;
    p.y -= c * 3 + d;
    return p;
}
fn shift7(a: int, b: int, c: int, d: int, e: int, f: int, p: Point) -> Point {
    let q = p;
    q.x += a + b * 2 + c * 3;
    q.y -= d + e * 2 + f * 3;
    return q;
}
fn roll(n: int, p: Point) -> int {
    let x = 0;
    let i = 0;
    while i < n {
        let q = p;
        q.x += i;
        x += q.x + q.y;
        i += 1;
    }
    return x;
}
fn unpack(item: Item, scale: int) -> int {
    match item {
        Item.None => { return -1; }
        Item.Some(p) => {
            let x = roll(4, p);
            return (x + p.x) * scale;
        }
    }
}
fn main() -> int {
    let p = Point { x: 15, y: 31 };
    let p3 = shift3(1,2,p);
    let p5 = shift5(1,2,3,4,p);
    let p7 = shift7(1,2,3,4,5,6,p);
    let x = unpack(Item.Some(p), 2);
    println(p.x,p.y,p3.x,p3.y,p5.x,p5.y,p7.x,p7.y,x);
    return 0;
}
"#;
    let dir = TestDir(temp_test_dir("mixed_registers"));
    let entry = dir.0.join("main.qed");
    fs::write(&entry, source).unwrap();
    for enabled in [false, true] {
        let opts = BuildOptions {
            opt: OptConfig { enabled },
            ..Default::default()
        };
        assert_eq!(
            compile_and_run(&dir.0, "main.qed", opts),
            (0, "15 31 16 29 19 18 29 -1 410\n".into())
        );
        // roll copies a Point each iteration while both counters remain
        // live. Only the unoptimized version should spill scalar locals.
        for target in [Target::Arm64Macos, Target::X86_64Linux, Target::X86_64Windows] {
            let text = asm(&entry, target, enabled);
            let body = function(&text, "__roll");
            let frame_load = match target {
                Target::Arm64Macos => "[x29, #",
                _ => "qword ptr [rbp",
            };
            assert_eq!(body.contains(frame_load), !enabled, "{target:?}: {body}");
        }
    }
}

#[test]
fn mixed_spills_nested_structs_and_calls_share_the_frame() {
    // V6 is 1024 bytes, beyond the ARM64 ldp/stp immediate range. Keep
    // more ints and doubles live over shift than the ABI can preserve in
    // registers, with an aggregate input, local copy and hidden result.
    let mut source = String::from("struct V0 { a: int, b: float }\n");
    for i in 1..=6 {
        let prev = i - 1;
        source.push_str(&format!("struct V{i} {{ a: V{prev}, b: V{prev} }}\n"));
    }
    source.push_str(r#"
fn shift(p: V0, n: int) -> V0 { p.a += n; p.b += 0.5; return p; }
fn edit(x: int, v: V6, y: float, z: int) -> V6 {
"#);
    for i in 1..=12 {
        source.push_str(&format!("let i{i} = x + {i}; let f{i} = y + {i}.0;\n"));
    }
    source.push_str(r#"
    let copy = v;
    copy.b.b.b.b.b.b = shift(v.a.a.a.a.a.a, z);
    copy.a.a.a.a.a.a.a += i1+i2+i3+i4+i5+i6+i7+i8+i9+i10+i11+i12;
    copy.a.a.a.a.a.a.b += f1+f2+f3+f4+f5+f6+f7+f8+f9+f10+f11+f12;
    return copy;
}
fn main() -> int {
    let p0 = V0 { a: 7, b: 2.5 };
"#);
    for i in 1..=6 {
        let prev = i - 1;
        source.push_str(&format!("let p{i} = V{i} {{ a: p{prev}, b: p{prev} }};\n"));
    }
    source.push_str(r#"
    let p = edit(3, p6, 2.0, 5);
    println(p.a.a.a.a.a.a.a, p.a.a.a.a.a.a.b, p.b.b.b.b.b.b.a, p.b.b.b.b.b.b.b,
            p6.a.a.a.a.a.a.a, p6.a.a.a.a.a.a.b);
    return 0;
}
"#);
    check_modes("mixed_spills", &source, "121 104.5 12 3 7 2.5\n");
}
