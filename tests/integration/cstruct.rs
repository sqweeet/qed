//! `extern struct`: the layout of C, checked against the C compiler. The
//! programs and what they print are in `cstruct/`.
use super::backend_audit::{check_all, modes};
use super::narrow::{check_c, lines};
use super::optimizer::asm;
use super::prover_audit::{proves, verify};
use super::*;

fn write(dir: &Path, files: &[(&str, &str)]) {
    for (name, text) in files {
        fs::write(dir.join(name), text).unwrap();
    }
}

/// `pointer.txt` starts with `sizeof` and `offsetof` as C sees them.
#[test]
fn c_and_qed_share_memory_through_pointers() {
    check_c("cstruct_pointer", include_str!("cstruct/pointer.qed"), include_str!("cstruct/pointer.c"),
        &lines(include_str!("cstruct/pointer.txt")));
}

/// Closures over pixels, points and headers. C does the same work, and the
/// program compares the results.
#[test]
fn closures_and_c_agree_on_a_larger_program() {
    check_c("cstruct_studio", include_str!("cstruct/studio.qed"), include_str!("cstruct/studio.c"),
        &lines(include_str!("cstruct/studio.txt")));
}

/// Only the C backend knows how each system passes a struct in registers.
/// The assembly backends must refuse, not guess.
#[test]
fn structs_cross_by_value_with_the_c_backend_only() {
    let dir = temp_test_dir("cstruct_value");
    write(&dir, &[
        ("value.qed", include_str!("cstruct/value.qed")), ("value.c", include_str!("cstruct/value.c")),
        ("calls.qed", include_str!("cstruct/calls.qed")), ("calls.c", include_str!("cstruct/calls.c")),
        ("shapes.qed", include_str!("cstruct/shapes.qed")),
        ("shared.qed", include_str!("cstruct/shared.qed")), ("shared.c", include_str!("cstruct/shared.c")),
    ]);
    for (name, expected) in [
        ("value", include_str!("cstruct/value.txt")),
        ("calls", include_str!("cstruct/calls.txt")),
        ("shared", include_str!("cstruct/shared.txt")),
    ] {
        let main = format!("{name}.qed");
        for (mode, mut opts) in modes() {
            opts.extra_c_files = vec![dir.join(format!("{name}.c"))];
            if mode.starts_with('c') {
                assert_eq!(compile_and_run(&dir, &main, opts), (0, lines(expected)), "{name}, {mode}");
            } else {
                let out = dir.join("refused");
                let error = qed::compile_to_binary(&dir.join(&main), &out, &opts).expect_err(mode);
                assert_eq!(error.code, "E0328", "{name}, {mode}: {error}");
            }
        }
    }
    let _ = fs::remove_dir_all(&dir);
}

/// In enums, lists, maps, arenas, generic code and variables of a module.
#[test]
fn a_c_layout_works_wherever_a_struct_does() {
    check_all("cstruct_mixed", include_str!("cstruct/mixed.qed"), &lines(include_str!("cstruct/mixed.txt")));
    check_all("cstruct_variables", include_str!("cstruct/variables.qed"), &lines(include_str!("cstruct/variables.txt")));
}

#[test]
fn size_of_counts_the_bytes_of_an_element() {
    check_all("cstruct_size", "extern struct Rgb { r: u8; g: u8; b: u8; }
extern struct Pair<T> { a: T; b: u8; }
struct Slots { a: u8; b: bool; c: Rgb; }
fn bytes<T>(items: T[]) -> int { return items.len * size_of<T>(); }
fn main() {
    println(size_of<Rgb>(), size_of<Pair<i16>>(), size_of<Pair<float>>(), size_of<Slots>(), size_of<int>());
    println(size_of<u8>(), size_of<f32>(), size_of<*Rgb>(), bytes([1.5]), bytes(make Rgb[5]));
    prove(size_of<Rgb>() == 3);
    let n: i32 = size_of<Rgb>();
    println(n);
}", "3 4 16 24 8\n1 4 8 8 15\n3\n");
    // It is not a reserved word.
    check_all("cstruct_own_size", "fn size_of<T>(x: T) -> int { return 77; }
fn main() { let n = size_of<u8>(4); let size_of = 3; println(n, size_of < 4); }", "77 true\n");
}

#[test]
fn the_prover_knows_the_fields_and_their_ranges() {
    proves("cstruct_fields", "extern struct Box { v: i32; tag: u8; flag: bool; }
fn set(b: *Box) ensures b.tag == 4 && b.flag && b.v == 7 { b.tag = 4; b.flag = true; b.v = 7; }
fn tag(b: *Box) -> int ensures result >= 0 && result <= 255 { return b.tag as int; }
fn main() { let b = new Box { v: 1, tag: 255, flag: false }; println(tag(b)); set(b); println(b.v); }
", "255\n7\n");
    for source in [
        // C reaches the box through the pointer inside of the struct.
        "extern struct Box { v: i32; } extern struct Ref { at: *Box; n: int; } extern fn poke(r: Ref) -> void;
fn f(b: *Box) -> i32 requires b != null ensures result == 1 { b.v = 1; poke(Ref { at: b, n: 1 }); return b.v; }",
        "extern struct Box { v: i32; } extern struct Ref { at: ptr; } extern fn poke(r: Ref) -> void;
fn f(b: *Box) -> i32 requires b != null ensures result == 1 { b.v = 1; poke(Ref { at: b }); return b.v; }",
        "extern struct Box { v: i32; } extern struct Ref { at: *Box; } extern fn poke(r: Ref) -> void;
let b: *Box = new Box { v: 1 };
fn f() -> i32 ensures result == 1 { b.v = 1; poke(Ref { at: b }); return b.v; }",
        "extern struct Rgb { r: u8; g: u8; b: u8; } let c: Rgb = Rgb { r: 1, g: 1, b: 1 };
fn f(p: *Rgb) -> u8 ensures result == 1 { c.r = 1; p.r = 2; return c.r; }",
        "extern struct Box { v: bool; }
fn f(a: *Box, b: *Box) -> bool requires a != null && b != null ensures result { a.v = true; b.v = false; return a.v; }",
        "extern struct Box { v: u8; }
fn f(a: *Box) -> bool requires a != null ensures result { let old = a.v; a.v += 1; return a.v > old; }",
    ] {
        let error = verify(&format!("{source}\nfn main() {{}}\n"), VerifyMode::Strict).expect_err(source);
        assert!(["E0401", "E0402"].contains(&error.code), "{source}\n{error}");
    }
}

#[test]
fn memory_behind_a_struct_passed_to_c_stays_tracked() {
    let error = verify("extern struct Box { v: i32; }
extern struct Ref { at: *Box; }
fn main() { let b = new Box { v: 1 }; let r = Ref { at: b }; free(b); println(r.at.v); }
extern fn free(p: ptr) -> void;", VerifyMode::Hybrid).unwrap_err();
    assert_eq!(error.code, "E0406", "{error}");
}

#[test]
fn types_without_a_c_layout_are_refused() {
    for (source, part) in [
        ("extern struct A { }", "no fields"),
        ("extern struct A { own s: str; }", "cannot own"),
        ("extern struct A { s: int[]; }", "int[]"),
        ("enum E { X, Y } extern struct A { e: E; }", "i32"),
        ("struct O { x: int; } extern struct A { o: O; }", "no C layout"),
        ("extern struct A { f: fn(int) -> int; }", "no C layout"),
        ("struct O { x: int; } extern fn f(o: O) -> void;", "'O' by value"),
        ("struct O { x: int; } extern fn f() -> O;", "'O' by value"),
        ("extern struct A { a: A; }", "infinite size"),
    ] {
        let error = verify(&format!("{source}\nfn main() {{}}\n"), VerifyMode::Hybrid).expect_err(source);
        assert_eq!(error.code, "E0301", "{source}: {error}");
        assert!(error.message.contains(part), "{source}: {error}");
    }
}

/// `--safe` clears memory before it gives it back, whatever the element size.
/// The C code replaces `free`, which only glibc allows this simply.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[test]
fn safe_mode_clears_whole_slices() {
    let dir = temp_test_dir("cstruct_wiped");
    write(&dir, &[("main.qed", include_str!("cstruct/wiped.qed")), ("wiped.c", include_str!("cstruct/wiped.c"))]);
    let opts = BuildOptions {
        protect: ProtectConfig { enabled: true, seed: Some(7) },
        extra_c_files: vec![dir.join("wiped.c")],
        ..Default::default()
    };
    assert_eq!(compile_and_run(&dir, "main.qed", opts), (0, "true\ntrue\n".into()));
    let _ = fs::remove_dir_all(&dir);
}

/// Runs with the C backend, the only one that passes a struct by value.
pub(crate) fn check_by_value(name: &str, source: &str, c: &str, expected: &str) {
    let dir = temp_test_dir(name);
    write(&dir, &[("main.qed", source), ("native.c", c)]);
    for (mode, mut opts) in modes().into_iter().filter(|(mode, _)| mode.starts_with('c')) {
        opts.extra_c_files = vec![dir.join("native.c")];
        assert_eq!(compile_and_run(&dir, "main.qed", opts), (0, expected.into()), "{mode}");
    }
    let _ = fs::remove_dir_all(&dir);
}

/// Structs use up the registers. Apple ARM64 packs the narrow arguments behind
/// them on the stack, other systems give each a word. A struct of floats takes
/// vector registers, a large one a pointer, and none is split.
#[test]
fn callbacks_find_narrow_arguments_on_the_stack() {
    check_by_value("cstruct_stack", include_str!("cstruct/stack.qed"), include_str!("cstruct/stack.c"),
        &lines(include_str!("cstruct/stack.txt")));
}

/// A call through a variable knows an `i32` as an `int` and an enum as a word.
#[test]
fn function_values_pack_narrow_arguments_on_the_stack() {
    check_by_value("cstruct_functions", include_str!("cstruct/functions.qed"), include_str!("cstruct/functions.c"),
        &lines(include_str!("cstruct/functions.txt")));
}

/// The assembly backends point to the place, not to the adapter behind it.
#[test]
fn a_refused_function_value_has_a_place() {
    let dir = temp_test_dir("cstruct_value_place");
    write(&dir, &[("main.qed", "extern struct P { a: int; }\nextern fn take(p: P, n: i32) -> int;\nfn main() { let f = take; }\n")]);
    let (_, opts) = modes().into_iter().find(|(mode, _)| !mode.starts_with('c')).unwrap();
    let error = qed::compile_to_binary(&dir.join("main.qed"), &dir.join("out"), &opts).unwrap_err();
    assert_eq!(error.code, "E0328");
    assert!(error.to_string().contains("main.qed:3:21"), "{error}");
    let _ = fs::remove_dir_all(&dir);
}

/// A struct is one parameter for the limit, in QED and for C.
#[test]
fn eight_structs_are_the_limit() {
    let source = |count: usize| {
        let list = |text: &dyn Fn(usize) -> String| (0..count).map(text).collect::<Vec<_>>().join(", ");
        let params = list(&|i| format!("p{i}: P"));
        (format!("extern struct P {{ a: int; b: int; }}
fn sum({params}) -> int {{ return {}; }}
fn main() {{ println(sum({})); }}\n", list(&|i| format!("p{i}.a * p{i}.b")).replace(", ", " + "),
            list(&|i| format!("P {{ a: {i}, b: {i} }}"))),
        format!("extern struct P {{ a: int; b: int; }}\nextern fn sum({params}) -> int;\nfn main() {{}}\n"))
    };
    check_all("cstruct_eight", &source(8).0, "140\n");
    verify(&source(8).1, VerifyMode::Hybrid).unwrap();
    for text in [source(9).0, source(9).1] {
        assert_eq!(verify(&text, VerifyMode::Hybrid).unwrap_err().code, "E0306");
    }
}

/// One store for each number of these arrays kept the C compiler busy for
/// minutes. The values cover each element type, padding and nesting.
#[test]
fn large_literals_are_constant_data() {
    let numbers = |count: usize, one: &dyn Fn(usize) -> String| (0..count).map(one).collect::<Vec<_>>().join(", ");
    let part = |k: usize, live: &str| format!(
        "Part {{ tag: {k}, a: [{}], b: [{}], c: [{}], d: [{}], on: true, at: Spot {{ x: -{k}, y: {live} }} }}",
        numbers(100, &|i| format!("{}", (i * 7 + k) % 256)), numbers(50, &|i| format!("-{}", i * 300 + k)),
        numbers(40, &|i| format!("{i}.5")), numbers(60, &|i| format!("-{}", i * 1000000007)));
    let source = format!("extern struct Spot {{ x: i32; y: float; }}
extern struct Part {{ tag: u8; a: u8[100]; b: i16[50]; c: f32[40]; d: int[60]; on: bool; at: Spot; }}
extern struct Part2 {{ first: Part; second: Part; }}
fn sum(p: Part) -> float {{
    let s = 0.0;
    for x in p.a {{ s += x as float; }} for x in p.b {{ s += x as float; }}
    for x in p.c {{ s += x as float; }} for x in p.d {{ s += x as float; }}
    return s + p.at.x as float + p.at.y;
}}
fn show(live: float) {{
    for round in 0..2 {{
        let two = Part2 {{ first: {}, second: {} }};
        println(sum(two.first), sum(two.second), two.first == two.second, two.second.on, two.second.tag);
        two.first.a[0] = 9;
        println(two.first.a[0], two.first.a[99], two.second.b[49], two.second.c[39], two.second.d[59]);
        let heap = new {};
        heap.d[1] = round;
        println(heap.d[1], heap.d[2], heap.at);
        free(heap);
    }}
}}
fn main() {{ show(2.5); }}
", part(1, "0.5"), part(2, "live"), part(3, "1.5"));
    let sum = |k: f64, y: f64| {
        let a: f64 = (0..100).map(|i| f64::from((i * 7 + k as i32) % 256)).sum();
        let b: f64 = (0..50).map(|i| f64::from(i * 300) + k).sum();
        a - b + (0..40).map(|i| f64::from(i) + 0.5).sum::<f64>() - 1770.0 * 1000000007.0 - k + y
    };
    let round = |i: usize| format!("{} {} false true 2\n9 {} -14702 39.5 -59000000413\n{i} -2000000014 Spot {{ x: -3, y: 1.5 }}\n",
        sum(1.0, 0.5), sum(2.0, 2.5), (99 * 7 + 1) % 256);
    check_all("cstruct_large_literal", &source, &(round(0) + &round(1)));
}

/// A few numbers of a large literal are known only at run time. They keep
/// their order, their width and the padding around them.
#[test]
fn large_literals_store_what_is_not_constant() {
    let list = |count: usize, live: &[(usize, &str)], one: &dyn Fn(usize) -> String| (0..count)
        .map(|i| live.iter().find(|(at, _)| *at == i).map_or_else(|| one(i), |(_, text)| (*text).into()))
        .collect::<Vec<_>>().join(", ");
    let big = |k: usize| format!("Big {{ a: [{}], b: [{}], c: [{}], on: next(3) > 2, d: [{}], at: spot({k}), e: [{}] }}",
        list(300, &[(0, "next(300) as u8"), (299, "next(-1) as u8")], &|i| format!("{}", i % 256)),
        list(70, &[(7, "next(40000) as i16")], &|i| format!("-{i}")),
        list(70, &[(1, "zero / zero"), (69, "0.1 as f32")], &|_| "-0.0".into()),
        list(70, &[(3, "next(1 << 40)")], &|i| format!("{i}")),
        list(2, &[(1, "Spot { x: next(9) as i32, y: 0.25 }")], &|_| "Spot { x: 4, y: 0.5 }".into()));
    let source = format!("extern struct Spot {{ x: i32; y: float; }}
extern struct Big {{ a: u8[300]; b: i16[70]; c: f32[70]; on: bool; d: int[70]; at: Spot; e: Spot[2]; }}
fn next(x: int) -> int {{ print(x, \"\"); return x; }}
fn spot(x: int) -> Spot {{ return Spot {{ x: next(x) as i32, y: 1.5 }}; }}
fn show<T>(p: T) {{
    let sum = 0;
    for x in p.a {{ sum += x as int; }} for x in p.b {{ sum += x as int; }} for x in p.d {{ sum += x; }}
    println(sum, p.a[0], p.a[299], p.b[7], p.b[69], p.c[0], p.c[1], p.c[69], p.on, p.d[3], p.at, p.e[0], p.e[1]);
}}
fn go(zero: f32) {{
    for round in 0..2 {{
        let p = {};
        println();
        show(p);
        p.a[1] = 200;
        let heap = new {};
        println();
        heap.d[0] = round;
        show(heap);
        free(heap);
    }}
}}
fn main() {{ go(0.0); }}
", big(5), big(6));
    let sum = 44 + 255 + (1..299).map(|i| i % 256).sum::<i64>() - 25536 - (69 * 70 / 2 - 7) + (69 * 70 / 2 - 3) + (1 << 40);
    let one = |k: usize, round: usize| format!("300 -1 40000 3 {} {k} 9 \n{} 44 255 -25536 -69 -0 nan 0.1 true 1099511627776 \
Spot {{ x: {k}, y: 1.5 }} Spot {{ x: 4, y: 0.5 }} Spot {{ x: 9, y: 0.25 }}\n", 1u64 << 40, sum + round as i64);
    check_all("cstruct_large_live", &source, &(one(5, 0) + &one(6, 0) + &one(5, 0) + &one(6, 1)));
}

/// One number that is not constant used to cost a store for each of the
/// others, and this program took a minute and a half to build.
#[test]
fn one_live_number_costs_one_store() {
    let dir = temp_test_dir("cstruct_live_stores");
    let numbers = (0..4096).map(|i| if i == 9 { "x".into() } else { i.to_string() }).collect::<Vec<_>>().join(", ");
    let source = format!("extern struct S {{ a: int[4096]; b: int[4096]; c: int[4096]; d: int[4096]; }}
fn go(x: int) -> int {{
    let s = S {{ a: [{numbers}], b: [{numbers}], c: [{numbers}], d: [{numbers}] }};
    let sum = 0;
    for v in s.a {{ sum += v; }} for v in s.b {{ sum += v; }} for v in s.c {{ sum += v; }} for v in s.d {{ sum += v; }}
    return sum;
}}
fn main() {{ println(go(5)); }}\n");
    write(&dir, &[("main.qed", &source)]);
    let (text, _) = qed::compile_to_c(&dir.join("main.qed"), &BuildOptions::default()).unwrap();
    assert!(text.lines().count() < 6000, "{} lines", text.lines().count());
    let expected = format!("{}\n", 4 * (4095 * 4096 / 2 - 4));
    // With `--safe` the function is longer than a conditional branch reaches.
    for (mode, opts) in modes().into_iter().filter(|(mode, _)| ["c", "asm", "safe"].contains(mode)) {
        assert_eq!(compile_and_run(&dir, "main.qed", opts), (0, expected.clone()), "{mode}");
    }
    let _ = fs::remove_dir_all(&dir);
}

/// Windows gives a stack more memory only if its next page is touched, and
/// ends a program that jumps over that page.
#[test]
fn a_large_frame_touches_every_page_of_the_stack() {
    let source = "extern struct Big { a: int[4096]; }
fn deep(n: int, x: float, last: int) -> int {
    let big = Big { a: [n; 4096] };
    big.a[0] = last;
    if n == 0 { return big.a[0] + big.a[4095] + x as int; }
    return deep(n - 1, x + 1.0, last + 1) + big.a[4095];
}
fn main() { println(deep(4, 0.5, 100)); }\n";
    check_all("cstruct_large_frame", source, "118\n");

    let dir = TestDir(temp_test_dir("cstruct_large_frame_text"));
    let entry = dir.0.join("main.qed");
    fs::write(&entry, source).unwrap();
    let text = asm(&entry, Target::X86_64Windows, true);
    let sizes = text.lines().filter_map(|line| line.trim().strip_prefix("sub rsp, ")?.parse::<usize>().ok());
    assert!(sizes.max().is_none_or(|size| size <= 2048), "{text}");
    assert!(text.contains("test qword ptr [rsp], rsp"), "{text}");
}
