//! Memory of freed objects that the next `new` takes over.
use super::*;
use backend_audit::check_all;

fn c_text(name: &str, source: &str, opts: &BuildOptions) -> String {
    let dir = TestDir(temp_test_dir(name));
    fs::write(dir.0.join("main.qed"), source).unwrap();
    qed::compile_to_c(&dir.0.join("main.qed"), opts).unwrap().0
}

const TREES: &str = r#"
struct Tree { own left: *Tree; own right: *Tree; }
struct Wide { a: int; own name: str; small: i16; own next: *Wide; b: float; }
fn build(depth: int) -> *Tree {
    if depth == 0 { return new Tree { left: null, right: null }; }
    return new Tree { left: build(depth - 1), right: build(depth - 1) };
}
fn count(t: *Tree) -> int { return if t == null { 0 } else { 1 + count(t.left) + count(t.right) }; }
fn chain(n: int) -> *Wide {
    let w: *Wide = null;
    for i in 0..n { w = new Wide { a: i, name: f"n{i}", small: 0, next: w, b: 0.0 }; }
    return w;
}
fn main() {
    let sum = 0;
    for i in 0..60 {
        sum += count(build(i % 12));
        let w = chain(i * 7);
        let at = w;
        while at != null { sum += at.small as int + at.a + at.name.len; at = at.next; }
        arena { let t = build(3); sum += count(t); }
    }
    let big = build(17);
    println(sum, count(big));
}
"#;

#[test]
fn objects_take_over_the_memory_of_freed_ones() {
    let text = c_text("pool_text", TREES, &BuildOptions::default());
    for part in ["qed_take(&qed_pools[0], 16)", "qed_take_zeroed(&qed_pools[3], 40)", "qed_give(&qed_pools[0]", "qed_empty_pools(); return"] {
        assert!(text.contains(part), "{part} is missing");
    }
    // Else C takes a new object for one that others may write to.
    assert!(text.contains("noinline, malloc)) void *qed_take("));
    let expected = {
        let trees: i64 = (0..60).map(|i| (2 << (i % 12)) - 1).sum::<i64>() + 60 * 15;
        let chains: i64 = (0..60).flat_map(|i| 0..i * 7).map(|k: i64| k + 1 + k.to_string().len() as i64).sum();
        format!("{} 262143\n", trees + chains)
    };
    check_all("pool_run", TREES, &expected);
}

#[test]
fn programs_with_threads_c_code_or_debug_info_use_malloc() {
    let with = |head: &str| format!("{head}\n{TREES}");
    let pooled = |name: &str, source: &str, opts: BuildOptions| c_text(name, source, &opts).contains("qed_pools");
    let plain = BuildOptions::default;
    assert!(pooled("pool_plain", TREES, plain()));
    assert!(!pooled("pool_thread", &with("import std.thread;"), plain()));
    assert!(!pooled("pool_tcp", &with("import std.tcp;"), plain()));
    assert!(!pooled("pool_c", &with("extern fn abs(n: i32) -> i32;"), plain()));
    assert!(!pooled("pool_debug", TREES, BuildOptions { debug: true, ..plain() }));
    assert!(!pooled("pool_no_opt", TREES, BuildOptions { opt: OptConfig { enabled: false }, ..plain() }));
}

/// Such a pointer may lead to a block of any size.
#[test]
fn a_struct_that_a_pointer_is_cast_to_uses_malloc() {
    let source = r#"
struct Pair { a: int; b: int; }
fn main() {
    let bytes = new u8[16];
    let view = bytes as ptr as *Pair;
    view.a = 3;
    println(view.a);
    let p = new Pair { a: 1, b: 2 };
    println(p.a + p.b);
}
"#;
    assert!(!c_text("pool_cast", source, &BuildOptions::default()).contains("qed_pools"));
    check_all("pool_cast_run", source, "3\n3\n");
}

/// A `*Item` may point into the array, and the lists are for 16 to 64 bytes.
#[test]
fn structs_in_arrays_and_big_ones_use_malloc() {
    let source = r#"
struct Item { a: int; b: int; }
struct Big { a: int; b: int; c: int; d: int; e: int; f: int; g: int; h: int; i: int; }
struct Small { a: int; }
fn main() {
    let items = make Item[4];
    items[1] = Item { a: 1, b: 2 };
    for i in 0..10 {
        let x = new Item { a: i, b: 1 };
        let y = new Big { a: i, b: 1, c: 2, d: 3, e: 4, f: 5, g: 6, h: 7, i: 8 };
        let z = new Small { a: i };
        items[2].a += x.a + y.a + z.a;
    }
    println(items[1].b, items[2].a);
}
"#;
    assert!(!c_text("pool_sizes", source, &BuildOptions::default()).contains("qed_pools"));
    check_all("pool_sizes_run", source, "2 135\n");
}

/// A loop over an object that nothing else holds keeps its fields in registers.
/// The lists would be a second pointer to it.
#[test]
fn objects_that_nothing_holds_use_malloc() {
    let source = r#"
import std.vec;
struct Point { x: int; y: int; }
struct Node { v: int; own items: *Vec<int>; }
fn main() {
    let sum = 0;
    for round in 0..5 {
        let all: *Vec<Point> = new_vec();
        for i in 0..100 { all.push(Point { x: i, y: round }); }
        for p in all { sum += p.x * p.y; }
        let nodes: *Vec<*Node> = new_vec();
        for i in 0..100 {
            let items: *Vec<int> = new_vec();
            items.push(i);
            nodes.push(new Node { v: round, items: items });
        }
        for n in nodes { sum += n.v + n.items.get(0); }
    }
    println(sum);
}
"#;
    let text = c_text("pool_held", source, &BuildOptions::default());
    let gives: Vec<_> = text.lines().filter(|line| line.contains("qed_give(&qed_pools")).collect();
    // `Node` and `Vec<int>`, but neither of the lists in `main`.
    assert!(gives.iter().any(|line| line.contains(", 16);")) && gives.iter().any(|line| line.contains(", 24);")), "{gives:?}");
    let alone = source.split("        let nodes").next().unwrap().to_string() + "    }\n    println(sum);\n}\n";
    assert!(!c_text("pool_alone", &alone, &BuildOptions::default()).contains("qed_pools"));
    check_all("pool_held_run", source, "75250\n");
}

/// The casts of the library are known. A directory of the program with the same
/// name may hold any: here a block of 16 bytes would come back as one of 48.
#[test]
fn casts_in_a_directory_named_std_count() {
    let dir = TestDir(temp_test_dir("pool_own_std"));
    fs::create_dir(dir.0.join("std")).unwrap();
    fs::write(dir.0.join("std/pun.qed"), "struct Small { a: int; b: int; }
struct Big { a: int; b: int; c: int; d: int; e: int; f: int; }
struct One { own x: *Small; }
struct Two { own x: *Big; }
fn view(o: *One) -> *Two { return o as *Two; }
").unwrap();
    fs::write(dir.0.join("main.qed"), "import \"std/pun.qed\" as p;
fn main() {
    let keep = new p.One { x: new p.Small { a: 1, b: 2 } };
    p.view(keep).x = null;
    let k = new p.Two { x: new p.Big { a: 1, b: 2, c: 3, d: 4, e: 5, f: 6 } };
    println(k.x.f);
}
").unwrap();
    let text = qed::compile_to_c(&dir.0.join("main.qed"), &BuildOptions::default()).unwrap().0;
    assert!(!text.contains("qed_pools"));
}

/// An object of a list holds the old values until the new ones are written.
/// A function with many literals copies some of them from constant data, with
/// the numbers that are only known at run time stored behind the copy.
#[test]
fn a_pooled_object_is_filled_from_constant_data_again() {
    const KINDS: usize = 30;
    let bytes = |k: usize| (0..20).map(|i| match i {
        3 => "n as u8".into(),
        _ => ((i * 11 + k) % 256).to_string(),
    }).collect::<Vec<_>>().join(", ");
    let cases: String = (0..KINDS).map(|k| format!(
        "    if kind == {k} {{ return new Node {{ next: next, part: Part {{ tag: {k}, wide: -{k}, bytes: [{}] }}, small: n as u8 }}; }}\n", bytes(k),
    )).collect();
    let source = format!("extern struct Part {{ tag: u8; wide: int; bytes: u8[20]; }}
struct Node {{ own next: *Node; part: Part; small: u8; }}
fn make_node(kind: int, n: int, own next: *Node) -> *Node {{
{cases}    return null;
}}
fn sum(node: *Node) -> int {{
    let s = node.part.tag as int * 1000000 + node.part.wide * 1000 + node.small as int;
    for i in 0..node.part.bytes.len {{ s += node.part.bytes[i] as int * (i + 1); }}
    return s;
}}
// The next object starts with these values if something is not written.
fn spoil(node: *Node) {{
    node.part.tag = 255; node.part.wide = -1; node.small = 255;
    for i in 0..node.part.bytes.len {{ node.part.bytes[i] = 255; }}
}}
fn place(node: *Node) -> str {{ return f\"{{node as ptr}}\"; }}
fn main() {{
    let total = 0;
    let same = 0;
    for round in 0..3 {{
        for kind in 0..{KINDS} {{
            let old = \"\";
            if true {{
                let first = make_node(kind, 200, make_node({KINDS} - 1 - kind, 100, null));
                total += sum(first) + sum(first.next);
                old = place(first);
                spoil(first.next);
                spoil(first);
            }}
            let again = make_node(kind, round + 1, null);
            let other = make_node({KINDS} - 1 - kind, round + 2, null);
            if place(again) == old || place(other) == old {{ same += 1; }}
            total += sum(again) + sum(other);
        }}
    }}
    println(total);
    //same
}}
");
    let sum = |k: usize, n: usize| -> i64 {
        let bytes: usize = (0..20).map(|i| (if i == 3 { n } else { (i * 11 + k) % 256 }) * (i + 1)).sum();
        (k * 1_000_000 - k * 1000 + n + bytes) as i64
    };
    let total: i64 = (0..3).flat_map(|round| (0..KINDS).map(move |k| (round, k))).map(|(round, k)| {
        let other = KINDS - 1 - k;
        sum(k, 200) + sum(other, 100) + sum(k, round + 1) + sum(other, round + 2)
    }).sum();

    let text = c_text("pool_constant_text", &source, &BuildOptions::default());
    // The value comes first, then the memory for it.
    let constants = text.split("static const unsigned long long k").skip(1);
    let pooled = constants.filter(|after| after.split("return").next().unwrap().contains("= qed_take_zeroed(&qed_pools[")).count();
    assert!(pooled >= 3, "{pooled} pooled objects with constant data");
    // Every mode, with freed memory overwritten, and no leaks.
    memory_audit::runs_everywhere("pool_constant", &source, &format!("{total}\n"));
    // `malloc` may give any block, a list gives the last one.
    memory_audit::runs_with("pool_constant_same", &source.replace("//same", "println(same);"), &format!("{total}\n{}\n", 3 * KINDS), BuildOptions::default());
}
