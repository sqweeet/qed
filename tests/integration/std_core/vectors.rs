use super::*;

#[test]
fn test_vec_edits_keep_order_and_ownership() {
    let src = r#"import std.vec { Vec, new_vec, with_capacity, from_slice, extend_slice, index_of, contains };
struct P { x: int; y: float; }
struct Node { id: int; own name: str; }
fn show(v: *Vec<int>) { print(v.len, ""); for x in v { print(x, ""); } println(""); }
fn shows(v: *Vec<str>) { print(v.len, ""); for x in v { print(x, ""); } println(""); }
fn main() -> int {
    let v = new_vec<int>();
    for i in 0..10 { v.push(i); }
    v.insert(0, 100); v.insert(5, 50); v.insert(v.len, 7);
    show(v);
    println(v.remove(0), v.swap_remove(1), v.pop());
    show(v);
    v.reverse(); show(v); v.swap(0, 1); show(v);
    println(v.first(), v.last(), index_of<int>(v, 50), contains<int>(v, 51));
    let w = from_slice<int>([1, 2, 3]);
    v.extend(w); show(v);
    v.truncate(3); show(v); v.truncate(-1); show(v); v.truncate(9); show(v);
    let s = from_slice<str>(["a", "b", "c"]);
    s.insert(1, "x"); s.insert(4, f"y{1}");
    shows(s); println(s.remove(0)); s.reverse(); s.swap(0, 2); shows(s);
    let t = new_vec<str>(); t.push("tail"); s.extend(t); shows(s);
    println(index_of<str>(s, "x"), contains<str>(s, "nope"));
    s.truncate(1); shows(s);
    let ps = new_vec<P>(); ps.push(P { x: 1, y: 2.0 }); ps.insert(0, P { x: 0, y: 1.0 }); ps.reverse(); println(ps.get(0).x, ps.get(1).y);
    let ns = new_vec<*Node>(); for i in 0..5 { ns.push(new Node { id: i, name: f"n{i}" }); }
    let n = ns.remove(2); println(n.name, ns.last().name); ns.swap(0, 3); println(ns.first().name); ns.truncate(1);
    return 0;
}
"#;
    assert_eq!(run_std_checked("vec_edits", src), "\
13 100 0 1 2 3 50 4 5 6 7 8 9 7 \n100 1 9\n10 0 7 2 3 50 4 5 6 7 8 \n\
10 8 7 6 5 4 50 3 2 7 0 \n10 7 8 6 5 4 50 3 2 7 0 \n7 0 5 false\n\
13 7 8 6 5 4 50 3 2 7 0 1 2 3 \n3 7 8 6 \n3 7 8 6 \n3 7 8 6 \n\
5 a x b c y1 \na\n4 b c y1 x \n5 b c y1 x tail \n3 false\n1 b \n1 1\nn2 n4\nn4\n");
}

/// audit app-speed: a Vec with a given capacity could not be built, and one
/// with capacity 0 would double to 0 forever.
#[test]
fn test_vec_capacity_edges() {
    let src = r#"import std.vec { Vec, new_vec, with_capacity, from_slice };
fn main() -> int {
    for cap in [-5, 0, 1, 8, 1000] {
        let v = with_capacity<int>(cap);
        for i in 0..100 { v.push(i); }
        let sum = 0;
        for x in v { sum += x; }
        println(v.len, sum, v.cap >= v.len);
    }
    let v = with_capacity<int>(1000);
    let before = v.cap;
    v.reserve(1000);
    println(v.cap == before, v.len);
    v.reserve(1001);
    println(v.cap > before, v.len);
    let empty = from_slice<int>(make int[0]);
    empty.reverse();
    empty.extend(new_vec<int>());
    println(empty.len, empty.is_empty());
    return 0;
}
"#;
    assert_eq!(run_std("vec_capacity", src),
        "100 4950 true\n100 4950 true\n100 4950 true\n100 4950 true\n100 4950 true\ntrue 0\ntrue 0\n0 true\n");
}

#[test]
fn test_vec_bounds_stop_the_program() {
    for call in ["v.insert(3, 1)", "v.insert(-1, 1)", "v.remove(2)", "v.swap_remove(2)", "v.swap(0, 2)"] {
        let src = format!("import std.vec {{ Vec, new_vec }};\nfn main(argc: int, argv: *str) -> int {{\n\
            let v = new_vec<int>();\nfor i in 0..argc + 1 {{ v.push(i); }}\n{call};\nprintln(\"after\");\nreturn 0;\n}}\n");
        let dir = TestDir(temp_test_dir("vec_bounds"));
        fs::write(dir.0.join("main.qed"), src).unwrap();
        let (code, out, err) = compile_and_watch(&dir.0, "main.qed", BuildOptions::default());
        assert_ne!(code, 0, "{call}: {out}");
        assert!(err.contains("CONTRACT VIOLATION") && out.is_empty(), "{call}: {out}{err}");
    }
}
