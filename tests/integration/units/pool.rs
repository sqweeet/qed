//! The memory of freed objects moves between the units of a program.
use super::*;

const NODES: &str = r#"
struct Node { own next: *Node; v: int; }
struct Wide { own next: *Wide; a: int; b: int; c: int; }
"#;

/// Each unit frees what the other one makes. With lists of its own a unit would
/// never see the block again, and `new` would get another one from `malloc`.
#[test]
fn a_unit_takes_the_memory_that_another_one_freed() {
    let p = Program::new();
    // Too long for a copy in the other unit.
    let long = |name: &str, head: &str, tail: &str| {
        let steps: String = (0..60).map(|i| format!("    s = (s ^ {i}) * 3 % 1000003;\n")).collect();
        format!("fn {name}({head} {{\n    let s = n;\n{steps}{tail}\n}}\n")
    };
    let nodes = [
        NODES.to_string(),
        long("node", "n: int) -> *Node", "    return new Node { next: null, v: s };"),
        long("drop_wide", "own w: *Wide, n: int) -> int", "    return s + w.a;"),
        padding("pad", 24),
    ];
    p.write("nodes.qed", &nodes.concat());
    let main = [
        "import nodes as nodes;\n".to_string(),
        long("wide", "n: int) -> *nodes.Wide", "    return new nodes.Wide { next: null, a: s, b: n, c: 0 };"),
        long("drop_node", "own w: *nodes.Node, n: int) -> int", "    return s + w.v;"),
        padding("far", 24),
        r#"
fn main() {
    let same = 0;
    let sum = 0;
    for i in 0..100 {
        let a = nodes.node(i);
        let old = f"{a as ptr}";
        sum += drop_node(move a, i);
        let b = nodes.node(i);
        if f"{b as ptr}" == old { same += 1; }
        let c = wide(i);
        let old_wide = f"{c as ptr}";
        sum += nodes.drop_wide(move c, i);
        let d = wide(i);
        if f"{d as ptr}" == old_wide { same += 1; }
        sum += b.v + d.a;
    }
    sum += nodes.pad_all() ^ far_all();
    println(same, sum != 0);
}
"#
        .to_string(),
    ];
    p.write("main.qed", &main.concat());
    let out = p.qedc(&["run", "main.qed"], &[]);
    assert!(p.objects().len() >= 2, "{:?}", p.objects());
    assert!(out.ends_with("200 true\n"), "{:?}", out.lines().last());
}
