//! Structs and enums with payloads as keys of `Map` and `Set`.

use super::backend_audit::check_all;
use super::memory_audit::{rejected, runs};

#[test]
fn structs_and_enums_are_keys() {
    runs("struct_keys", KEYS, OUTPUT);
    check_all("struct_keys_modes", KEYS, OUTPUT);
}

const KEYS: &str = r##"import std.map { add, keys, values }; import std.set { items };
struct P { x: int; y: int; }
struct City { own name: str; zip: int; }
struct Wide { p: P; b: bool; k: Kind; c: u8; }
enum Kind { A, B }
enum Tok { Num(int), Word(str), At(P), End }
struct Fold { own s: str; }
impl Fold {
    fn equals(self, o: Fold) -> bool { return self.s.lower() == o.s.lower(); }
    fn hash(self) -> int { return self.s.len; }
}
fn city(i: int) -> City { return City { name: f"c{i % 7}", zip: i }; }
fn main() {
    let m: *Map<P, int> = new_map();
    for x in 0..300 { for y in 0..300 { m[P { x: x, y: y - 150 }] = x * y; } }
    println(m.len, m[P { x: 12, y: -140 }], m.contains(P { x: 300, y: 0 }));
    m[P { x: 1, y: 1 }] += 5; println(m[P { x: 1, y: 1 }], m.remove(P { x: 1, y: 1 }), m.contains(P { x: 1, y: 1 }));
    let c: *Map<City, str> = new_map(); for i in 0..20 { c[city(i)] = f"v{i}"; }
    println(c.len, c[city(9)], c.get_or(city(99), "none")); let k = city(5); c[k.clone()] = "five"; println(c[k], k);
    let n: *Map<City, int> = new_map(); for i in 0..9 { add(n, city(i % 3), i); } println(n);
    for key, v in n { print(key.name, v, ""); } println(""); let i = n.entry(k, 3); println(n.value_at(i), k.name, n.take(k), n.len);
    println(keys(n)); let nc = n.clone(); n.clear(); println(nc.len, n.len, nc[city(1)]);
    let w: *Set<Wide> = new_set(); println(w.insert(Wide { p: P { x: 1, y: 2 }, b: true, k: Kind.B, c: 3 }), w.insert(Wide { p: P { x: 1, y: 2 }, b: true, k: Kind.B, c: 3 }), w.contains(Wide { p: P { x: 1, y: 2 }, b: false, k: Kind.B, c: 3 }));
    let t: *Map<Tok, int> = new_map(); t[Tok.Num(1)] = 1; t[Tok.Word("a" + "b")] = 2; t[Tok.At(P { x: 1, y: 1 })] = 3; t[Tok.End] = 4; t[Tok.Num(1)] += 10;
    println(t[Tok.Num(1)], t[Tok.Word("ab")], t[Tok.At(P { x: 1, y: 1 })], t[Tok.End], t.contains(Tok.Num(2)), t.len);
    let f: *Set<Fold> = new_set(); f.insert(Fold { s: "Ab" }); println(f.insert(Fold { s: "aB" }), f.len, items(f));
}
fn values_of(m: *Map<int, City>) -> *Vec<City> { return values(m); }
"##;
const OUTPUT: &str = r##"90000 120 false
156 true false
20 v9 none
five City { name: "c5", zip: 5 }
{City { name: "c0", zip: 0 }: 9, City { name: "c1", zip: 1 }: 12, City { name: "c2", zip: 2 }: 15}
c0 9 c1 12 c2 15 
3 c5 Some(3) 3
[City { name: "c0", zip: 0 }, City { name: "c1", zip: 1 }, City { name: "c2", zip: 2 }]
3 0 12
true false false
11 2 3 4 false 4
false 1 [Fold { s: "Ab" }]
"##;

const HEAD: &str = r#"
struct Far { x: float; }
struct Node { p: *Node; }
struct In { n: Node; }
struct Same { a: int; }
impl Same { fn equals(self, o: Same) -> bool { return true; } }
struct City { own n: str; }
"#;

/// The error stands where the program names the map, once.
#[test]
fn keys_without_a_hash_are_refused() {
    for (name, body, part) in [
        ("key_float", "let m: *Map<Far, int> = new_map();", "its field 'x'"),
        ("key_pointer", "let m: *Set<In> = new_set();", "its field 'p': a '*Node' has no hash"),
        ("key_equals", "let m: *Map<Same, int> = new_map();", "`fn hash(self) -> int`"),
        ("key_slice", "let m: *Map<int[], int> = new_map();", "a 'int[]' has no hash"),
    ] {
        let source = format!("{HEAD}fn main() {{\n    {body}\n}}");
        rejected(name, &source, "E0301", &[part, "(main.qed:9:5)"]);
    }
}

#[test]
fn a_map_owns_its_keys() {
    let main = r#"fn main() { let m: *Map<City, int> = new_map(); let k = City { n: "a" }; m[k] = 1; println(m[k]); }"#;
    rejected("key_moved", &format!("{HEAD}{main}"), "E0406", &["use of moved value 'k'", "k.clone()"]);
    let main = r#"fn main() { let m: *Map<City, int> = new_map(); m[City { n: "a" }] = 1; for k, v in m { k.n = "b"; } }"#;
    rejected("key_changed", &format!("{HEAD}{main}"), "E0406", &["is only a copy"]);
}
