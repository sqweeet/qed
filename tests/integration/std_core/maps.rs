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

/// first() walked over every removed entry again, so emptying a map of 100 000
/// entries from the front took seconds, and so did an LRU cache.
#[test]
fn test_map_takes_entries_from_the_front_in_constant_time() {
    let src = r#"import std.map { Map, new_map };
import std.set { Set, new_set };
fn main() -> int {
    let n = 500000;
    let m = new_map<int, int>();
    let s = new_set<int>();
    for i in 0..n { m.insert(i, i); s.insert(i); }
    let ordered = true;
    // Evict the oldest entry for every new one.
    for i in 0..n {
        let old = m.first();
        if m.key_at(old) != i { ordered = false; }
        m.remove_at(old);
        m.insert(n + i, i);
    }
    println(ordered, m.len, m.key_at(m.first()));
    let sum = 0;
    while !m.is_empty() { let i = m.first(); sum += m.value_at(i); m.remove_at(i); s.remove_at(s.first()); }
    println(sum, m.first(), s.first(), s.len);
    // Both ends in turn, then the map starts again from nothing.
    for i in 0..10 { m.insert(i, i); }
    m.remove(0); m.remove(9); m.remove(1); m.remove(8); m.remove(5);
    for (let i = m.first(); i >= 0; i = m.next(i)) { print(m.key_at(i), ""); }
    m.insert(0, 0);
    println(m.key_at(m.first()), m.len);
    return 0;
}
"#;
    let start = std::time::Instant::now();
    assert_eq!(run_std("map_front", src), "true 500000 500000\n124999750000 -1 -1 0\n2 3 4 6 7 2 6\n");
    assert!(start.elapsed().as_secs() < 60, "{:?}", start.elapsed());
}

/// A node, a slice or the text inside an enum has one owner, the map. Copying
/// all values gave each a second one and freed it twice. get() and get_or()
/// lend the value, and the loan ends when the map changes.
#[test]
fn test_map_keeps_one_owner_of_its_values() {
    let head = "import std.map { Map, new_map, values };\nimport std.option { Option };\nstruct Node { id: int; }\n";
    let nodes = "let m = new_map<int, *Node>();\nm.insert(1, new Node { id: 1 });\n";
    let slices = "let m = new_map<int, int[]>();\nm.insert(1, [1, 2]);\n";
    let texts = "let m = new_map<int, Option<str>>();\nm.insert(1, Option.Some(f\"{1}\"));\n";
    for body in [
        format!("{nodes}let all = values<int, *Node>(m); println(all.len);"),
        format!("{texts}let all = values<int, Option<str>>(m); println(all.len);"),
        format!("{nodes}let o = m.get(1); m.remove(1); match o {{ Option.Some(n) => {{ println(n.id); }} Option.None => {{}} }}"),
        format!("{nodes}let n = m.get_or(1, null); m.insert(2, new Node {{ id: 2 }}); if n != null {{ println(n.id); }} m.clear(); if n != null {{ println(n.id); }}"),
        format!("{nodes}println(m.at(1).id, m.remove(1), m.at(1).id); let n = m.at(1); println(n.id, m.remove(1)); println(n.id);"),
        format!("{slices}let s = m.get_or(1, make int[0]); m.clear(); println(s.len, s[0]);"),
        format!("{texts}let o = m.get(1); m.clear(); match o {{ Option.Some(t) => {{ match t {{ Option.Some(s) => {{ println(s); }} Option.None => {{}} }} }} Option.None => {{}} }}"),
    ] {
        let dir = TestDir(temp_test_dir("map_get_owner"));
        fs::write(dir.0.join("main.qed"), format!("{head}fn main() {{\n{body}\n}}\n")).unwrap();
        let err = qed::compile_to_binary(&dir.0.join("main.qed"), &bin_path(&dir.0, "main"), &BuildOptions::default())
            .expect_err("a second owner must not compile");
        assert_eq!(err.code, "E0406", "{body}\n{err}");
    }
    let lent = format!("{head}fn main() -> int {{\n{nodes}\
        for i in 0..3 {{ match m.get(1) {{ Option.Some(n) => {{ n.id += 1; println(n.id); }} Option.None => {{ println(\"none\"); }} }} }}\n\
        let n = m.get_or(2, null); println(n == null, m.len);\n\
        let words = new_map<int, str>(); words.insert(1, f\"w{{1}}\"); let w = words.get_or(1, \"\"); words.clear(); println(w);\n\
        return 0;\n}}\n");
    assert_eq!(run_std("map_lends", &lent), "2\n3\n4\ntrue 1\nw1\n");
}

/// The ways to reach such values, and enums without an owner, which do copy.
#[test]
fn test_map_borrows_values_with_one_owner() {
    let src = r#"import std.map { Map, new_map };
import std.option { Option };
import std.vec { Vec, new_vec };
struct Point { x: int; y: int; }
fn main() -> int {
    let texts = new_map<str, Option<str>>();
    texts.insert("a", Option.Some(f"text {1}"));
    texts.insert("b", Option.None);
    for i in 0..3 {
        match texts.at("a") { Option.Some(t) => { print(t, ""); } Option.None => { print("none "); } }
    }
    println(texts.len);
    let lists = new_map<str, *Vec<int>>();
    lists.insert("k", new_vec<int>());
    lists.at("k").push(5);
    lists.at("k").push(6);
    println(lists.at("k").len);
    let points = new_map<int, Point>();
    points.insert(1, Point { x: 3, y: 4 });
    println(points.at(1).y, points.get_or(2, Point { x: 0, y: 9 }).y);
    let maybe = new_map<int, Option<int>>();
    maybe.insert(1, Option.Some(7));
    match maybe.get_or(1, Option.None) { Option.Some(n) => { println(n); } Option.None => { println("none"); } }
    return 0;
}
"#;
    assert_eq!(run_std("map_borrow", src), "text 1 text 1 text 1 2\n2\n4 9\n7\n");
}
