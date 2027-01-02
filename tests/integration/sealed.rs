//! Only the standard library writes the fields of `Vec`, `Map`, `Set` and
//! `StrBuf`: `v.len = 100000; v[99999]` read beyond the buffer.
use super::*;
use super::backend_audit::check_all;
use super::prover_audit::{proves, refuses, traps};

fn sealed(name: &str, body: &str) {
    refuses(name, "E0313", &format!("fn main() {{ {body} }}"));
}

#[test]
fn fields_of_containers_are_read_only() {
    sealed("vec data", "let v = new_vec<int>(); v.data = new int[2];");
    sealed("vec cap", "let v = new_vec<int>(); v.cap = 9;");
    sealed("vec data moved", "let v = new_vec<int>(); let d = move v.data;");
    sealed("vec data freed", "let v = new_vec<int>(); free(v.data);");
    sealed("vec data freed later", "let v = new_vec<int>(); defer free(v.data);");
    sealed("vec of strings", "let v = new_vec<str>(); v.push(f\"a{1}\"); v.len = 0;");
    sealed("map len", "let m = new_map<int, int>(); m.len = 0;");
    sealed("map in a set", "let s = new_set<int>(); s.map.head = 4;");
    sealed("set map", "let s = new_set<int>(); s.map = null;");
    sealed("set len", "let s = new_set<int>(); s.len += 1;");
    sealed("text cap", "let b = new_strbuf(); b.cap = 100000;");
    sealed("vec literal", "let v = new Vec<int> { data: new int[1], len: 9, cap: 9 };");
    sealed("text literal", "let b = StrBuf { data: null, len: 9, cap: 9 };");
    sealed("a tuple target", "let s = new_set<int>(); let x = 0; (s.len, x) = (4, 1);");
    sealed("a closure", "let m = new_map<int, int>(); let f = fn() { m.used = 0; }; f();");
    refuses("a generic function", "E0313", "fn wipe<T>(v: *Vec<T>) { v.len = 0; }\nfn main() { let v = new_vec<str>(); wipe(v); }");
    refuses("a variable of the module", "E0313", "let v: *Vec<int> = new_vec<int>();\nfn main() { v.cap = 5; }");
}

#[test]
fn a_list_can_only_get_shorter() {
    refuses("longer", "E0402", "fn main() { let v = new_vec<int>(); v.push(1); v.len = 100000; let i = 99999; println(v[i]); }");
    refuses("a tuple member", "E0402", "fn main() { let t = (new_vec<int>(), 5); t.0.len = t.1; }");
    refuses("negative", "E0402", "fn main() { let v = new_vec<int>(); v.len -= 1; }");
    refuses("inside a loop", "E0410", "fn main() { let v = new_vec<int>(); v.push(1); for x in v { v.len = 0; println(x); } }");
    traps("sealed_helper", "fn cut(v: *Vec<int>, n: int) { v.len = n; }\nfn main() { let v = new_vec<int>(); v.push(1); cut(v, 1); println(v); cut(v, 2); println(v); }", "[1]\n");
    traps("sealed_closure", "fn main() { let v = new_vec<int>(); v.push(1); let f = fn(n: int) { v.len = n; }; f(0); println(v); f(1); println(v); }", "[]\n");
    traps("sealed_match", "enum E { A(*Vec<int>), B }\nfn main() { let e = E.A(new_vec<int>()); match e { E.A(v) => { v.push(3); v.len = 1; println(v); v.len = -1; } E.B => {} } println(0); }", "[3]\n");
    traps("sealed_text", "fn cut(b: *StrBuf, n: int) { b.len = n; }\nfn main() { let b = new_strbuf(); b.append(\"hello\"); cut(b, 2); println(b.to_str()); cut(b, 3); println(b.to_str()); }", "he\n");
}

#[test]
fn shortening_is_proven_and_works_everywhere() {
    proves("sealed_count", r#"
fn count(v: *Vec<int>, e: int) -> int {
    if e >= 0 && e <= v.len { v.len = e; prove(v.len == e); }
    prove(v.len >= 0);
    return make int[v.len].len;
}
fn main() { let v = new_vec<int>(); v.push(1); v.push(2); println(count(v, 1), count(v, 7)); }
"#, "1 1\n");
    check_all("sealed_shorter", r#"
struct P { x: int; y: int; }
struct Holder { own v: *Vec<int>; }
let shared: *Vec<int> = new_vec<int>();
fn grow(v: *Vec<int>) -> int { for i in 0..100 { v.push(i); } return 50; }
fn half<T>(v: *Vec<T>) { v.len /= 2; }
fn main() {
    let h = new Holder { v: new_vec<int>() };
    h.v.len = grow(h.v);
    half(h.v);
    println(h.v.len, h.v.data[24], h.v.cap >= 100);
    let ps = new_vec<P>();
    ps.push(P { x: 1, y: 2 });
    ps.push(P { x: 3, y: 4 });
    ps.len = 1;
    ps[0].x = 9;
    ps.push(P { x: 5, y: 6 });
    println(ps);
    shared.push(1);
    shared.push(2);
    shared.len -= 1;
    println(shared);
    let names = new_vec<str>();
    for i in 0..3 { names.push(f"n{i}"); }
    names.shorten(1);
    println(names);
    let b = new_strbuf();
    b.append("hello");
    b.len = 2;
    b.append("y");
    println(b.to_str());
}
"#, "25 24 true\n[P { x: 9, y: 2 }, P { x: 5, y: 6 }]\n[1]\n[\"n0\"]\nhey\n");
}

/// A struct of the program may have the same fields, and even the same name.
#[test]
fn other_containers_stay_open() {
    check_all("sealed_own", r#"
struct List<T> { own data: *T; len: int; cap: int; }
struct StrBuf { own data: *u8; len: int; cap: int; }
fn main() {
    let v = new List<int> { data: new int[4], len: 1, cap: 4 };
    v.len = 9;
    v.cap = 2;
    let b = new StrBuf { data: new u8[4], len: 1, cap: 4 };
    b.len = 77;
    b.data = new u8[5];
    let taken = move b.data;
    free(v.data);
    v.data = null;
    println(v.len, v.cap, b.len);
}
"#, "9 2 77\n");
}

/// Only the library frees entries by their marks. A file of the program whose name ends
/// like `map.qed` keeps the ordinary rules, whatever its structs look like.
#[test]
fn a_bitmap_of_the_program_is_not_a_map() {
    let dir = TestDir(temp_test_dir("bitmap"));
    let module = "struct MapTile { own keys: *str; own vals: *int; own states: *u8; cap: int; }\n\
                  fn build() -> *MapTile {\n\
                      let k = new str[2]; k[0] = \"a\"; k[1] = \"b\";\n\
                      let v = new int[2]; let s = new u8[2]; s[0] = 1; s[1] = 1;\n\
                      return new MapTile { keys: k, vals: v, states: s, cap: 1000000 };\n}\n";
    for name in ["bitmap", "map", "tiles"] {
        fs::write(dir.0.join(format!("{name}.qed")), module).unwrap();
        let main = format!("import \"{name}.qed\";\nfn main() {{ let t = {name}.build(); println(t.keys[1], t.cap); }}\n");
        fs::write(dir.0.join("main.qed"), main).unwrap();
        for safe in [&[][..], &["--safe"]] {
            let output = Command::new(env!("CARGO_BIN_EXE_qedc")).current_dir(&dir.0).args(["run", "main.qed"]).args(safe).output().unwrap();
            assert!(output.status.success(), "{name} {safe:?}\n{}", String::from_utf8_lossy(&output.stderr));
            assert_eq!(String::from_utf8_lossy(&output.stdout).trim_end(), "b 1000000", "{name} {safe:?}");
        }
    }
}
