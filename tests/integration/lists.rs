//! Methods of slices and `Vec`, and functions that compare structs.
use super::*;
use backend_audit::check_all;

#[test]
fn lists_have_methods_without_an_import() {
    check_all("list_methods", r#"
const TABLE = [3, 1];
enum Color { Red, Green }
struct Node { own name: str; k: int; }
struct Bag<T> { v: T; }
impl<T> Bag<T> { fn sort(self) -> int { return 7; } }
fn list() -> int[] { return [3, 1]; }
fn has<T>(items: T[], x: T) -> bool { return items.contains(x); }
fn main() {
    let a = [3, 1, 2];
    a.sort();
    println(a, a.is_sorted(), a.min(), a.max(), a.contains(9), a.index_of(3), a.binary_search(2), a.lower_bound(9));
    a.reverse();
    println(a, list().contains(3), TABLE.max(), has([1], 1), has(["a"], "b"));
    let s = "d a c".split(" ");
    s.sort();
    println(s, s.join("+"), s.contains("c"), s.index_of("x"));
    let t = ["b" + "2", "b", "a"];
    t.sort();
    println(t, t.join("-"));
    t.sort_by(fn(x: str, y: str) -> int => y.compare(x));
    println(t);
    t.reverse();
    println(t);
    let rows = [[3, 1], [2], []];
    rows.sort_by(fn(x: int[], y: int[]) -> int => x.len - y.len);
    println(rows, rows.contains([2]));
    let v = new_vec<*Node>();
    for i in 0..15 { v.push(new Node { name: f"n{i}", k: (i * 4) % 15 }); }
    v.sort_by(fn(x: *Node, y: *Node) -> int => x.k - y.k);
    println(v[0].name, v[1].name, v[14].name);
    println([Color.Green, Color.Red].index_of(Color.Red), [Some(1), None].contains(None));
    let bytes = "hello".bytes();
    bytes.sort();
    println(bytes, [2.5, 1.5].max(), (new Bag { v: 1 }).sort());
}
"#, "[1, 2, 3] true 1 3 false 2 1 3\n[3, 2, 1] true 3 true false\n[\"a\", \"c\", \"d\"] a+c+d true -1\n\
     [\"a\", \"b\", \"b2\"] a-b-b2\n[\"b2\", \"b\", \"a\"]\n[\"a\", \"b\", \"b2\"]\n[[], [2], [3, 1]] true\nn0 n4 n11\n1 true\n\
     [101, 104, 108, 108, 111] 2.5 7\n");
}

#[test]
fn list_methods_check_their_elements() {
    let dir = TestDir(temp_test_dir("list_method_errors"));
    let path = dir.0.join("main.qed");
    for (body, code, text) in [
        ("[P { a: 1 }].sort();", "E0317", "'sort' does not work with elements of the type 'P'"),
        ("println([1].join(\",\"));", "E0317", "'join' does not work with elements of the type 'int'"),
        ("[1].shuffle();", "E0317", "type 'int[]' has no method 'shuffle'"),
        ("let v = new_vec<int>(); v.shuffle();", "E0317", "has no method 'shuffle'"),
        ("[1].contains(\"a\");", "E0301", "argument 1 of 'contains' expects 'int'"),
        ("[1].sort(1);", "E0318", "expects 0 argument(s)"),
        ("let e: int[] = []; println(e.max());", "E0402", "items.len > 0"),
        ("W.sort();", "E0320", "its elements cannot change"),
        ("W.reverse();", "E0320", "its elements cannot change"),
    ] {
        let source = format!(
            "const W = [\"b\", \"a\"];\nstruct P {{ a: int; }}\nfn main() {{ {body} }}\n"
        );
        fs::write(&path, source).unwrap();
        let err = qed::verify_file(&path, VerifyMode::Hybrid, true).expect_err(body);
        assert_eq!(err.code, code, "{body}: {err}");
        assert!(err.message.contains(text), "{body}: {err}");
    }
}

#[test]
fn function_values_take_structs() {
    check_all("struct_parameters", r#"
struct Person { name: str; age: int; }
struct Big { a: int; b: float; c: str; d: u8; e: bool; }
struct Holder { p: Person; f: fn(Person) -> int; }
fn grow(p: Person) -> int { p.age += 100; return p.age; }
fn mix(x: Big, k: int, y: Big) -> int { x.a += k; println(x, y.b); return x.a * 10 + y.a; }
fn apply(f: fn(Big, int, Big) -> int, b: Big) -> int { return f(b, 7, Big { a: 5, b: 1.5, c: "q", d: 3, e: true }); }
fn two(a: Person, b: Person) -> int { return a.age * 10 + b.age; }
fn older(p: *Person) -> Person { p.age += 1; return Person { name: "", age: p.age }; }
fn or_zero(o: Option<int>) -> int { return o.unwrap_or(0); }
fn main() {
    let people = new_vec<Person>();
    for i in 0..20 { people.push(Person { name: "p", age: (i * 7) % 20 }); }
    people.sort_by(fn(a: Person, b: Person) -> int => b.age - a.age);
    println(people[0], people[19].age);
    let f = grow;
    println(f(people[0]), people[0].age);
    let holder = new Holder { p: Person { name: "h", age: 8 }, f: grow };
    println(holder.f(holder.p), holder.p.age);
    let big = Big { a: 1, b: 2.5, c: "x", d: 9, e: false };
    println(apply(mix, big), big.a);
    let both = two;
    let p = new Person { name: "o", age: 1 };
    println(both(older(p), older(p)));
    let options = [Some(2), None, Some(1)];
    options.sort_by(fn(a: Option<int>, b: Option<int>) -> int => or_zero(a) - or_zero(b));
    println(options);
}
"#, "Person { name: \"p\", age: 19 } 0\n119 19\n108 8\nBig { a: 8, b: 2.5, c: \"x\", d: 9, e: false } 1.5\n85 1\n23\n\
     [None, Some(1), Some(2)]\n");
}

#[test]
fn generic_code_moves_values_of_any_type() {
    check_all("generic_move", r#"
struct Cell<T> { own v: T; }
impl<T> Cell<T> { fn take(self) -> T { return move self.v; } }
fn swap<T>(a: T[], i: int, j: int) requires i >= 0 && i < a.len && j >= 0 && j < a.len {
    let t = move a[i];
    a[i] = move a[j];
    a[j] = t;
}
fn main() {
    let a = [1, 2];
    swap(a, 0, 1);
    let s = ["a", "b" + "c"];
    swap(s, 0, 1);
    let g = [[1], [2, 3]];
    swap(g, 0, 1);
    let c = new Cell { v: "x" + "y" };
    println(a, s, g, c.take(), (new Cell { v: 5 }).take());
}
"#, "[2, 1] [\"bc\", \"a\"] [[2, 3], [1]] xy 5\n");
}
