//! Names that the compiler keeps for itself, and names that only look like it.
use super::*;
use backend_audit::check_all;

fn refused(source: &str) -> String {
    let dir = TestDir(temp_test_dir("reserved_names"));
    let path = dir.0.join("main.qed");
    fs::write(&path, source).unwrap();
    match qed::verify_file(&path, VerifyMode::Hybrid, true) {
        Ok(_) => panic!("accepted:\n{source}"),
        Err(error) => error.to_string(),
    }
}

#[test]
fn names_of_the_compiler_are_refused() {
    let shape = "interface G { fn f(self) -> int; }\nstruct A { x: int; }\n\
                 impl G for A { fn f(self: *A) -> int { return self.x; } }\n";
    for (name, source) in [
        ("__impl_A__f", format!("{shape}fn main() {{ let a = A {{ x: 1 }}; println(__impl_A__f(a)); }}")),
        ("__impl_A__g", format!("{shape}fn __impl_A__g(a: *A) -> int {{ return 1; }}\nfn main() {{}}")),
        ("__m0_A", format!("{shape}fn main() {{ let g: G = G.__m0_A(new A {{ x: 2 }}); println(g.f()); }}")),
        ("__qed_nobody", format!("{shape}fn main() {{ let g: G = G.__qed_nobody(5); g.f(); }}")),
        ("__m0", format!("{shape}fn f(a: *__m0.A) {{}}\nfn main() {{}}")),
        ("__Tuple2", "fn main() { let t: __Tuple2<int, int> = (1, 2); println(t.0); }".to_string()),
        ("__qed_panic", "fn main() { __qed_panic(\"no\", \"here\"); }".to_string()),
        ("__qed_hash", "fn main() { println(f\"{__qed_hash(3)}\"); }".to_string()),
        ("__qed_x", "fn main() { let __qed_x = 3; println(__qed_x); }".to_string()),
    ] {
        let error = refused(&source);
        assert!(error.contains("E0234") && error.contains(&format!("'{name}' belongs to the compiler")), "{error}");
    }
    let error = refused("fn main() {\n    println(1);\n    println(f\"a {__qed_clone(1)}\");\n}\n");
    assert!(error.contains("main.qed:3:18"), "{error}");
    // This name was a variant that no type has, and a call on it never ended.
    let error = refused(&format!("{shape}fn main() {{ let g: G = G.__nobody(5); g.f(); }}"));
    assert!(error.contains("E0327"), "{error}");
}

/// Everything else may begin with `__`, also names that the compiler used once.
#[test]
fn other_names_may_begin_with_two_underscores() {
    check_all("own_underscores", r#"
import std.map { Map };
let count: str = "a".repeat(3);
struct __S { __f: int; }
enum __E { __A(int), __B, __main, __m1x }
struct __Env_0 { x: int; }
struct P { own s: str; }
impl P { fn __show(self: *P) -> int { return 7; } }
fn __start() -> int { return 1; }
fn __started() -> int { return 2; }
fn __init_count() -> int { return 3; }
fn __fn_1(x: int) -> int { return x + 40; }
fn __call_0() -> int { return 5; }
fn __show_P(x: int) -> str { return "wrong"; }
fn __hash_P(x: int) -> int { return 6; }
fn __test_0() -> int { return 8; }
fn __m() -> int { return 9; }
fn __Tuple() -> int { return 10; }
fn main() {
    let __s = __S { __f: 2 };
    match __E.__A(__s.__f) { __E.__A(__v) => { println(__v); } _ => {} }
    println(__E.__main, __E.__m1x);
    println(count, __start(), __started(), __init_count(), __call_0());
    let __env = 1; let __arg0 = 2; let __to = 3; let __closure = 4;
    let f = fn(x: int) -> int { return x + __env + __arg0 + __to + __closure; };
    println(f(10), __fn_1(2), [1, 2].map(f));
    let p = P { s: "x" };
    println(p, p.clone() == p, p.__show(), __show_P(1), __hash_P(1), __test_0(), __m(), __Tuple());
    println(__qed_offset("abc", 1) as str);
    let __match = [1, 2]; let __for_data = ["k".repeat(2)]; let __for_iter = 5;
    for s in __for_data { println(s, __for_iter); }
    let (__a, __b) = (0, __match[1]); println(__a, __b);
}
"#, "2\n__main __m1x\naaa 1 2 3 5\n20 42 [11, 12]\nP { s: \"x\" } true 7 wrong 6 8 9 10\nbc\nkk 5\n0 2\n");
}

/// The compiler took each `__x` for a variable of its own, which never changes.
#[test]
fn operands_with_underscores_keep_the_value_they_had() {
    let source = |x: &str| format!(
        "fn two(a: int, b: int) -> int {{ return a * 10 + b; }}\n\
         fn main() {{ let {x} = 1; println(two({x}, if true {{ {x} += 1; {x} }} else {{ 0 }})); }}\n"
    );
    check_all("underscore_operand", &source("x"), "12\n");
    check_all("underscore_operand", &source("__x"), "12\n");
}

/// Data of the compiler and functions of the program have different symbols.
#[test]
fn functions_may_be_called_like_data_of_the_compiler() {
    let source = r#"
let count = 3;
let name: str = "x";
let table: int[] = [1, 2, 3];
fn variables() -> int { return 5; }
fn memory() -> int { return 6; }
fn const_table() -> int { return 7; }
fn test_0() -> int { return 100; }
fn main() {
    count += 1;
    name = f"{count}";
    println(name, variables(), memory(), const_table(), table[1], test_0());
}
test "first" { assert(test_0() == 100); assert(variables() == 5); }
"#;
    check_all("symbols_of_data", source, "4 5 6 7 2 100\n");
    let dir = TestDir(temp_test_dir("symbols_of_tests"));
    fs::write(dir.0.join("main.qed"), source).unwrap();
    for mode in [&[][..], &["--backend", "asm"], &["--safe"], &["--safe", "--no-opt"]] {
        let output =
            Command::new(env!("CARGO_BIN_EXE_qedc")).current_dir(&dir.0).args(["test", "main.qed"]).args(mode).output();
        let output = output.unwrap();
        assert!(output.status.success(), "{mode:?} {output:?}");
    }
}

/// The compiler calls methods with these names to reach `v[i].x` in place.
#[test]
fn methods_named_like_helpers_of_containers_find_an_index() {
    let source = r#"
import std.vec;
struct C { at: int; }
struct T { x: int; y: int; }
impl C { fn position(self) -> int { self.at += 1; return self.at; } fn check_index(self, i: int) -> int { self.at += i; return self.at; } }
fn my__position() -> int { println("p"); return 1; }
fn main() {
  let c = new C { at: 0 }; let a = make T[9];
  a[c.position()].x += 5; a[my__position()].y = 2; a[c.check_index(3)].x += c.position(); println(a[1].x, a[1].y, a[4].x, c.at);
  let v = new_vec<T>(); v.push(T { x: 1, y: 1 }); v.push(T { x: 2, y: 2 });
  c.at = 0; v[c.position()].x += 3; v[my__position()].y = c.position(); println(v[1].x, v[1].y);
  c.at = 0; v.data[c.position()].x += 3; v.data[c.check_index(0)].x += c.position(); println(v[1].x);
}
"#;
    check_all("own_position", source, "p\n5 2 5 5\np\n5 2\n10\n");
}
