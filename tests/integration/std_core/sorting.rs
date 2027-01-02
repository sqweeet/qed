use super::*;

#[test]
fn test_sort_types_comparators_and_search() {
    let src = r#"import std.sort as sort;
import std.vec { Vec, new_vec, from_slice };
struct P { k: int; tag: int; }
struct Node { k: int; own name: str; }
fn by_k(a: *P, b: *P) -> int { return a.k - b.k; }
fn by_node(a: *Node, b: *Node) -> int { return b.k - a.k; }
fn down(a: int, b: int) -> int { if a > b { return -1; } if a < b { return 1; } return 0; }
fn main() -> int {
    let a = [5, -3, 9, 0, -9223372036854775807, 9223372036854775807, 5];
    sort.sort<int>(a); for x in a { print(x, ""); } println(sort.is_sorted<int>(a));
    let f = [1.5, -0.0, 0.0, -2.25, 0.0 / 0.0, 1e300, -1e300];
    sort.sort<float>(f); for x in f { print(x, ""); } println("");
    let b = [200 as u8, 3 as u8, 255 as u8, 0 as u8];
    sort.sort<u8>(b); for x in b { print(x, ""); } println("");
    let v = from_slice<str>(["pear", "apple", "fig", "", "жук"]);
    sort.sort_strings(v); for x in v { print(f"[{x}]", ""); } println("");
    let ps = new_vec<*P>(); for i in 0..100 { ps.push(new P { k: i % 7, tag: i }); }
    sort.sort_vec_by<*P>(ps, by_k);
    let bad = 0; let pk = -1; let pt = -1;
    for x in ps { if x.k < pk || (x.k == pk && x.tag < pt) { bad += 1; } pk = x.k; pt = x.tag; }
    println(bad, ps.len);
    let ns = new_vec<*Node>(); for i in 0..30 { ns.push(new Node { k: i * 7 % 30, name: f"n{i}" }); }
    sort.sort_vec_by<*Node>(ns, by_node); assert(ns.len > 0); println(ns.first().k, ns.last().k, ns.last().name);
    sort.sort_by<int>(a, down); println(a[0], a[6]);
    sort.reverse<int>(a); println(sort.binary_search<int>(a, 5), sort.binary_search<int>(a, 6), sort.lower_bound<int>(a, 6), sort.lower_bound<int>(a, -9223372036854775807));
    println(sort.min<int>(a), sort.max<int>(a), sort.max<float>([1.0, 3.0, 2.0]));
    let e = make int[0]; sort.sort<int>(e); sort.sort_by<int>(e, down); println(e.len, sort.binary_search<int>(e, 1), sort.is_sorted<int>(e));
    let iv = from_slice<int>([3, 1, 2]); sort.sort_vec<int>(iv); println(sort.binary_search_vec<int>(iv, 3), sort.lower_bound_vec<int>(iv, 9));
    return 0;
}
"#;
    assert_eq!(run_std_checked("sort_types", src), "-9223372036854775807 -3 0 5 5 9 9223372036854775807 true\n-1e+300 -2.25 -0 0 1.5 1e+300 nan \n0 3 200 255 \n[] [apple] [fig] [pear] [жук] \n0 100\n29 0 n0\n9223372036854775807 -9223372036854775807\n3 -1 5 0\n-9223372036854775807 9223372036854775807 3\n0 -1 true\n2 3\n");
}

/// Eight shapes of input at every short length and around the algorithm switch.
#[test]
fn test_sort_agrees_across_algorithms_and_is_stable() {
    let src = r#"import std.sort as sort;
import std.random as r;
import std.vec { Vec, new_vec };
struct K { key: int; at: int; }
fn by_key(a: *K, b: *K) -> int { return a.key - b.key; }
fn asc(a: int, b: int) -> int { if a < b { return -1; } if a > b { return 1; } return 0; }
fn value(shape: int, i: int, n: int) -> int {
    if shape == 0 { return i; }
    if shape == 1 { return n - i; }
    if shape == 2 { return i % 3; }
    if shape == 3 { return 7; }
    if shape == 4 { return r.range(-100, 100); }
    if shape == 5 { return r.range(-9223372036854775807, 9223372036854775807); }
    if shape == 6 { if i == n - 1 { return -1; } return i; }
    if i < n / 2 { return i; }
    return n - i;
}
// The same numbers sorted three ways must agree, and the order of equal keys
// must survive sort_by.
fn check(shape: int, n: int) -> int {
    let a = make int[n]; let b = make int[n]; let f = make float[n]; let c = make u8[n];
    let ks = new_vec<*K>();
    for i in 0..n {
        let x = value(shape, i, n);
        a[i] = x; b[i] = x; f[i] = x as float; c[i] = (x & 255) as u8;
        ks.push(new K { key: x / 4294967296 % 1000 + x % 1000, at: i });
    }
    sort.sort<int>(a); sort.sort_by<int>(b, asc); sort.sort<float>(f); sort.sort<u8>(c);
    sort.sort_vec_by<*K>(ks, by_key);
    let bad = 0;
    for i in 0..n { if a[i] != b[i] || a[i] as float != f[i] { bad += 1; } }
    if !sort.is_sorted<int>(a) || !sort.is_sorted<u8>(c) || !sort.is_sorted<float>(f) { bad += 1; }
    let key = 0; let at = -1; let first = true;
    for k in ks {
        if !first && (k.key < key || (k.key == key && k.at < at)) { bad += 1; }
        first = false; key = k.key; at = k.at;
    }
    if n > 0 {
        let probe = a[n / 2];
        let hit = sort.binary_search<int>(a, probe);
        if hit < 0 || a[hit] != probe || (hit > 0 && a[hit - 1] == probe) { bad += 1; }
    }
    return bad;
}
fn main() -> int {
    let bad = 0;
    for shape in 0..8 {
        for n in 0..60 { bad += check(shape, n); }
        for n in [399, 400, 401, 1000, 5000] { bad += check(shape, n); }
    }
    println("bad", bad);
    return 0;
}
"#;
    assert_eq!(run_std_checked("sort_agrees", src), "bad 0\n");
}

/// audit app-speed/no-sort-builder-split-in-std: every project wrote its own
/// quicksort, quadratic on inputs like these.
#[test]
fn test_sort_has_no_quadratic_input() {
    let src = r#"import std.sort as sort;
fn asc(a: int, b: int) -> int { if a < b { return -1; } if a > b { return 1; } return 0; }
// Inputs that make a quicksort with a middle or median-of-three pivot quadratic.
fn main() -> int {
    let n = 1000000;
    let a = make int[n]; let b = make int[n];
    for i in 0..n { let x = i; if i % 2 == 0 { x = n - i; } a[i] = x; b[i] = x; }
    sort.sort<int>(a); sort.sort_by<int>(b, asc);
    println(sort.is_sorted<int>(a), sort.is_sorted<int>(b));
    for i in 0..n { a[i] = 1; b[i] = 1; }
    a[n - 1] = 0; b[n - 1] = 0;
    sort.sort<int>(a); sort.sort_by<int>(b, asc);
    println(a[0], b[0], a[1], b[n - 1]);
    return 0;
}
"#;
    let start = std::time::Instant::now();
    assert_eq!(run_std("sort_worst", src), "true true\n0 0 1 1\n");
    assert!(start.elapsed().as_secs() < 30, "{:?}", start.elapsed());
}

/// sort_strings compares the first eight bytes as one number. Most strings here
/// share them, end inside them or hold bytes above 127.
#[test]
fn test_sort_strings_agrees_with_a_comparator() {
    let src = r#"import std.sort as sort;
import std.str as str;
import std.vec { Vec, new_vec };
fn compare(a: str, b: str) -> int { return str.compare(a, b); }
fn main() -> int {
    let parts = ["", "a", "b", "ab", "same8byt", "same8byte", "ж", "я", "\n", "~"];
    let x = 88172645463325252;
    let bad = 0;
    for round in 0..300 {
        let a = new_vec<str>();
        let b = new_vec<str>();
        for i in 0..round {
            x = x ^ (x << 13); x = x ^ ((x >> 7) & 144115188075855871); x = x ^ (x << 17);
            let s = f"{parts[(x >> 8) & 7]}{parts[(x >> 16) & 7]}{parts[2 + ((x >> 24) & 7)]}";
            a.push(f"{s}");
            b.push(f"{s}");
        }
        sort.sort_strings(a);
        sort.sort_vec_by<str>(b, compare);
        for i in 0..round { if str.compare(a.get(i), b.get(i)) != 0 { bad += 1; } }
    }
    let v = new_vec<int>();
    v.push(4); v.push(-2); v.push(9);
    println(bad, sort.min_vec<int>(v), sort.max_vec<int>(v));
    return 0;
}
"#;
    assert_eq!(run_std_checked("sort_strings", src), "0 -2 9\n");
}

/// 0.0 / 0.0 is a negative NaN on x86-64, and the order of the bits put that
/// one before every number. min and max depended on where a NaN stood.
#[test]
fn test_sort_places_every_nan_last() {
    let src = r#"import std.sort as sort;
import std.fmt as fmt;
fn main() -> int {
    let nan = make float[2];
    let bits = nan.ptr as ptr as *int;
    bits[0] = 0x7FF8000000000000;
    bits[1] = bits[0] | (1 << 63);
    let a = [1.5, nan[1], -2.0, nan[0], 0.0, -0.0, nan[1], 1.0 / 0.0, -1.0 / 0.0];
    println(sort.min<float>(a), sort.max<float>(a), sort.max<float>([nan[0], 2.0, nan[1], 1.0]), sort.min<float>([nan[1]]) != 0.0);
    sort.sort<float>(a);
    for x in a { print(fmt.number(x), ""); }
    println(sort.binary_search<float>(a, 1.5));
    let many = make float[1000];
    for i in 0..1000 { if i % 10 == 0 { many[i] = nan[i / 10 % 2]; } else { many[i] = (500 - i) as float; } }
    sort.sort<float>(many);
    let bad = 0;
    for i in 0..1000 { if (many[i] != many[i]) != (i >= 900) { bad += 1; } }
    println(bad);
    return 0;
}
"#;
    assert_eq!(run_std_checked("sort_nan", src), "-inf inf 2 true\n-inf -2 -0 0 1.5 inf nan nan nan 4\n0\n");
}

#[test]
fn test_sort_slices_of_interface_values() {
    let src = r#"
import std.sort;
interface Shape { fn area(self) -> int; }
struct Sq { a: int; }
struct Named { own name: str; a: int; }
impl Shape for Sq { fn area(self) -> int { return self.a; } }
impl Shape for Named { fn area(self) -> int { return self.a; } }
fn show(v: Shape[]) { for s in v { print(s.area(), ""); } println(""); }
fn main() {
    let v = make Shape[3];
    v[0] = new Sq { a: 3 }; v[1] = new Named { name: f"n{1}", a: 1 }; v[2] = new Sq { a: 2 };
    v.sort_by(fn(a: Shape, b: Shape) -> int { return a.area() - b.area(); });
    show(v);
    v.reverse();
    show(v);
    v.sort_by_key(fn(s: Shape) -> int { return s.area(); });
    show(v);
}
"#;
    crate::backend_audit::check_all("std_sort_interfaces", src, "1 2 3 \n3 2 1 \n1 2 3 \n");
}
