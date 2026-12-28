use super::*;

#[test]
fn test_map_and_set_accessors_order_and_ownership() {
    let src = r#"import std.map as map;
import std.map { Map, new_map, map_with_capacity };
import std.set as set;
import std.set { Set, new_set };
import std.option { Option };
enum Color { Red, Green, Blue }
struct Node { id: int; own name: str; }
fn main() -> int {
    // Values with one owner are borrowed.
    let nodes = map_with_capacity<str, *Node>(100);
    for i in 0..50 { nodes.insert(f"n{i}", new Node { id: i, name: f"node {i}" }); }
    println(nodes.at("n7").name, nodes.at("n7").id, nodes.find("nope"));
    let i = nodes.find("n9");
    if i >= 0 { println(nodes.key_at(i), nodes.value_at(i).name); nodes.set_at(i, new Node { id: 0, name: f"replaced {i}" }); }
    nodes.insert("n9", new Node { id: 1, name: f"again {i}" });
    print(nodes.at("n9").name, "");
    println(nodes.remove("n9"), nodes.remove("n9"), nodes.len);
    // Counting words, in the order they first appear.
    let counts = new_map<str, int>();
    for w in ["the", "cat", "the", "", "dog", "the", ""] { map.add<str>(counts, w, 1); }
    for (let k = counts.first(); k >= 0; k = counts.next(k)) { print(f"[{counts.key_at(k)}]", counts.value_at(k), ""); }
    println("");
    // Removing the current entry inside the loop.
    for (let k = counts.first(); k >= 0; k = counts.next(k)) { if counts.value_at(k) == 1 { counts.remove_at(k); } }
    println(counts.len, counts.get_or("cat", 0), counts.get_or("the", 0));
    let colors = new_map<Color, int>();
    colors.insert(Color.Blue, 3); colors.insert(Color.Red, 1);
    match colors.get(Color.Blue) { Option.Some(v) => { println("blue", v); } Option.None => { println("no"); } }
    println(colors.contains(Color.Green));
    let bytes = new_map<u8, bool>();
    for b in "hello" { bytes.insert(b, true); }
    println(bytes.len);
    let s = new_set<str>();
    println(s.insert("a"), s.insert("b"), s.insert("a"), s.len);
    s.remove("a"); s.insert("c"); s.insert("a");
    for x in set.items<str>(s) { print(x, ""); }
    for (let k = s.first(); k >= 0; k = s.next(k)) { print(s.item_at(k), ""); }
    println(s.is_empty());
    let empty = new_map<int, int>();
    let none = map.keys<int, int>(empty);
    println(empty.first(), none.len, empty.remove(1), empty.get_or(1, 7));
    empty.clear(); empty.insert(-1, -1); println(empty.at(-1));
    return 0;
}
"#;
    assert_eq!(run_std("map_api", src), "node 7 7 -1\nn9 node 9\nagain 9 true false 49\n[the] 3 [cat] 1 [] 2 [dog] 1 \n2 0 3\nblue 3\nfalse\n4\ntrue true false 2\nb c a b c a false\n-1 0 false 7\n-1\n");
}

/// Random inserts and removes against a plain array, checked in full on the way.
#[test]
fn test_map_agrees_with_a_model_under_churn() {
    let src = r#"import std.map as map;
import std.map { Map, new_map, map_with_capacity };
import std.random as r;
import std.vec { Vec, new_vec };
// A plain array indexed by the key is the model: -1 means absent.
fn check(m: *Map<int, int>, s: *Map<str, str>, model: int[], live: int) -> int {
    let bad = 0;
    if m.len != live || s.len != live { bad += 1; }
    let seen = 0;
    for (let i = m.first(); i >= 0; i = m.next(i)) {
        let k = m.key_at(i);
        if k < 0 || k >= model.len || model[k] != m.value_at(i) { bad += 1; }
        seen += 1;
    }
    if seen != live { bad += 1; }
    for k in 0..model.len {
        if m.get_or(k, -1) != model[k] { bad += 1; }
        let got = s.get_or(f"key {k}", "-1");
        let want = f"{model[k]}";
        if got != want { bad += 1; }
        if s.contains(f"key {k}") != (model[k] >= 0) { bad += 1; }
    }
    return bad;
}
fn main() -> int {
    let bad = 0;
    for round in 0..40 {
        let size = 1 + round * 7;
        let model = make int[size];
        for k in 0..size { model[k] = -1; }
        let m = new_map<int, int>();
        let s = new_map<str, str>();
        let live = 0;
        for step in 0..600 {
            let k = r.range(0, size);
            // Rounds lean towards inserting or removing.
            if r.range(0, 10) < 2 + round % 7 {
                let fresh = m.insert(k, step);
                if s.insert(f"key {k}", f"{step}") != fresh || fresh != (model[k] < 0) { bad += 1; }
                if fresh { live += 1; }
                model[k] = step;
            } else {
                let gone = m.remove(k);
                if s.remove(f"key {k}") != gone || gone != (model[k] >= 0) { bad += 1; }
                if gone { live -= 1; }
                model[k] = -1;
            }
            if step % 60 == 0 { bad += check(m, s, model, live); }
            if step == 300 && round % 5 == 0 {
                m.clear(); s.clear(); live = 0;
                for q in 0..size { model[q] = -1; }
            }
        }
        bad += check(m, s, model, live);
    }
    println("bad", bad);
    return 0;
}
"#;
    assert_eq!(run_std_checked("map_model", src), "bad 0\n");
}

/// audit app-speed/map-int-hash-low-bits and map-layout-and-tombstones: 40000
/// keys i * 65536 took 2.3 s, and one key going in and out grew the table to
/// 514 MB.
#[test]
fn test_map_has_no_slow_key_sets_and_no_tombstone_growth() {
    let src = r#"import std.map { Map, new_map };
import std.str as s;
// Key sets that a one-round or low-bit hash turns into one long run.
fn fill(name: str, step: int, n: int) {
    let m = new_map<int, int>();
    for i in 0..n { m.insert(i * step, i); }
    let sum = 0;
    for i in 0..n { sum += m.get_or(i * step, 0); }
    println(name, m.len, sum);
}
fn main() -> int {
    let n = 200000;
    fill("1", 1, n);
    fill("4096", 4096, n);
    fill("65536", 65536, n);
    fill("1<<32", 4294967296, n);
    fill("1<<40", 1099511627776, n);
    fill("1<<44", 17592186044416, n);
    let grid = new_map<int, int>();
    for y in 0..500 { for x in 0..500 { grid.insert((y << 32) | x, x); } }
    println("grid", grid.len);
    // Texts that differ in one place only.
    let words = new_map<str, int>();
    let dots = s.repeat(".", 40);
    for i in 0..n { words.insert(f"{dots}{i}{dots}", i); }
    println("text", words.len, words.get_or(f"{dots}777{dots}", 0));
    // One key in and out, twenty million times: the table must not grow.
    let queue = new_map<int, int>();
    for i in 0..20000000 { queue.insert(i, i); queue.remove(i); }
    println("queue", queue.len, queue.cap);
    // The same with a window of live keys.
    for i in 0..2000000 { queue.insert(i, i); if i >= 1000 { queue.remove(i - 1000); } }
    println("window", queue.len, queue.cap < 5000);
    return 0;
}
"#;
    let start = std::time::Instant::now();
    assert_eq!(run_std_checked("map_keys", src), "1 200000 19999900000\n4096 200000 19999900000\n65536 200000 19999900000\n1<<32 200000 19999900000\n1<<40 200000 19999900000\n1<<44 200000 19999900000\ngrid 250000\ntext 200000 777\nqueue 0 6\nwindow 1000 true\n");
    assert!(start.elapsed().as_secs() < 60, "{:?}", start.elapsed());
}

/// get() copies. Handing out a second owner of a node freed it twice.
#[test]
fn test_map_get_rejects_values_with_one_owner() {
    let head = "import std.map { Map, new_map, values };\nimport std.option { Option };\nstruct Node { id: int; }\n";
    for (body, code) in [
        ("match m.get(1) { Option.Some(n) => { println(n.id); } Option.None => {} }", "E0406"),
        ("let all = values<int, *Node>(m); println(all.len);", "E0406"),
    ] {
        let dir = TestDir(temp_test_dir("map_get_owner"));
        let src = format!("{head}fn main() {{\nlet m = new_map<int, *Node>();\nm.insert(1, new Node {{ id: 1 }});\n{body}\n}}\n");
        fs::write(dir.0.join("main.qed"), src).unwrap();
        let err = qed::compile_to_binary(&dir.0.join("main.qed"), &bin_path(&dir.0, "main"), &BuildOptions::default())
            .expect_err("a copy of an owned pointer must not compile");
        assert_eq!(err.code, code, "{err}");
    }
}
