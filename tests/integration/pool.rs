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
