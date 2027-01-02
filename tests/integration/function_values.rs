//! `fn(...) -> ... { ... }` in the place of an expression.

use super::*;

const PRELUDE: &str = r#"
import std.sort { sort_by };
import std.vec { Vec, new_vec };
struct N { v: int; own s: str; }
struct Command { name: str; run: fn(int) -> int; }
fn node(v: int) -> *N { return new N { v: v, s: f"n{v}" }; }
fn each(v: *Vec<int>, f: fn(int) -> void) { for x in v { f(x); } }
fn apply<T, U>(x: T, f: fn(T) -> U) -> U { return f(x); }
fn best<T>(a: T[], better: fn(T, T) -> bool) -> T {
    let found = a[0];
    for x in a { if better(x, found) { found = x; } }
    return found;
}
fn least<T>(a: T[]) -> T { return best(a, fn(x: T, y: T) -> bool => x < y); }
fn run(x: int, f: fn(int) -> int = fn(x: int) -> int => x * 2) -> int { return f(x); }
"#;

#[test]
fn functions_are_written_where_they_are_used() {
    backend_audit::check_all("function_values", &(PRELUDE.to_string() + r#"
fn main() {
    let inc = fn(x: int) -> int { return x + 1; };
    println(inc(1));
    let a = [3, 1, 2];
    sort_by(a, fn(x: int, y: int) -> int => y - x);
    println(a);
    let nodes = [node(2), node(1)];
    sort_by(nodes, fn(a: *N, b: *N) -> int => a.v - b.v);
    for n in nodes { print(n.s, ""); free(n); }
    let v = new_vec<int>();
    v.push(1);
    v.push(2);
    each(v, fn(x: int) { print(x * 10, ""); });
    each(v, fn(x: int) => print(x, ""));
    println();
    println(apply(4, fn(x: int) -> float => x as float / 8.0), apply("ab", fn(s: str) -> int => s.len));
    println(least([3, 1, 2]), least([2.5, 0.5]), best(["aa", "b", "ccc"], fn(a: str, b: str) -> bool => a.len > b.len));
    println(run(4), run(4, fn(x: int) -> int => x + 1));
    let ops: (fn(int, int) -> int)[] = [fn(a: int, b: int) -> int => a + b, fn(a: int, b: int) -> int => a - b];
    println(ops[0](5, 3), ops[1](5, 3));
    let commands = [new Command { name: "neg", run: fn(x: int) -> int => -x }];
    for c in commands { println(c.name, c.run(4)); free(c); }
    let nested = fn(x: int) -> int { let double = fn(y: int) -> int => y * 2; return double(x) + 1; };
    if nested(5) == 11 { println("nested"); }
}
"#), "2\n[3, 2, 1]\nn1 n2 10 20 1 2 \n0.5 2\n1 0.5 ccc\n8 5\n8 2\nneg -4\nnested\n");
}

#[test]
fn errors_name_the_function_by_its_line() {
    for (body, code, text) in [
        ("let k = 3; let f: fn(int) -> int = fn(x: int) -> int => x + k;", "E0301", "expected 'fn(int) -> int', found 'closure(int) -> int'"),
        ("let f = fn(x: int) -> int => x + zz;", "E0309", "undefined variable or constant 'zz'"),
        ("let f = fn(x: int) -> int { };", "E0305", "function 'fn at line 16' returns 'int'"),
        ("let f = fn(x: int) -> int => \"a\";", "E0301", "expected 'int', found 'str'"),
        ("fn inner(x: int) { }", "E0205", "has no name of its own"),
        ("println(f\"{fn() -> int => 1}\");", "E0229", "inside a format string"),
        ("let f = fn(own n: *N) { };", "E0301", "consuming `own` parameter"),
    ] {
        let dir = TestDir(temp_test_dir("function_value_errors"));
        fs::write(dir.0.join("main.qed"), format!("{PRELUDE}fn main() {{ {body} }}")).unwrap();
        let err = qed::verify_file(&dir.0.join("main.qed"), VerifyMode::Hybrid, true).expect_err(body);
        assert_eq!(err.code, code, "{body}: {err}");
        assert!(err.message.contains(text), "{body}: {err}");
    }
}

/// The caller keeps the place for the result, as in a direct call.
#[test]
fn functions_return_structs_and_enums() {
    backend_audit::check_all("function_results", RESULTS, RESULTS_TEXT);
    memory_audit::runs("function_results_memory", RESULTS, RESULTS_TEXT);
}

const RESULTS: &str = r##"struct P { x: int; y: float; z: int; }
struct Row { own city: str; n: int; }
struct Ops { build: fn(int) -> P; name: str; }
enum Shape { Dot, Line(int), Text(str) }
fn mk(i: int) -> P { return P { x: i, y: i as float / 2.0, z: -i }; }
fn neg(i: int) -> P { return P { x: -i, y: 0.5, z: i }; }
fn row(i: int) -> Row { return Row { city: f"c{i}", n: i }; }
fn shape(i: int) -> Shape { if i == 0 { return Shape.Dot; } if i == 1 { return Shape.Line(5); } return Shape.Text(f"t{i}"); }
fn find(i: int) -> Option<Row> { if i > 1 { return Some(row(i)); } return None; }
fn pick(b: bool) -> fn(int) -> P { return if b { mk } else { neg }; }
fn sum(a: P, b: P, k: int) -> int { return a.x * 100 + b.x * 10 + k; }
fn mix(a: float, p: P, b: float, i: int) -> P { return P { x: p.x + i, y: a + b + p.y, z: p.z }; }
fn map<T, U>(v: *Vec<T>, f: fn(T) -> U) -> *Vec<U> { let out: *Vec<U> = new_vec(); for x in v { out.push(f(x)); } return out; }
fn main() {
    let f = mk; println(f(3).x, f(4).y, f(5)); let p = f(6); p.x = 1; println(p, pick(false)(7), pick(true)(8).z);
    let g = row; let r = g(1); r.city = r.city + "!"; println(r, g(2).city); g(3);
    let o = Ops { build: neg, name: "neg" }; println(o.build(4), sum(o.build(1), f(2), f(3).z));
    let m = mix; println(m(1.5, f(2), 2.5, 7), m(0.5, m(1.0, f(1), 1.0, 1), 0.25, 2));
    let s = shape; for i in 0..3 { match s(i) { Shape.Dot => { println("dot"); } Shape.Line(n) => { println("line", n); } Shape.Text(t) => { println(t); } } }
    let h = find; println(h(1).is_none(), h(5)); if let Some(x) = h(6) { x.city = x.city + "?"; println(x.city); }
    let v: *Vec<int> = new_vec(); for i in 0..3 { v.push(i); }
    println(map(v, row), map(v, mk).len, map(v, shape), map(map(v, row), fn(r: Row) -> str { return r.city + "."; }));
    println(map(v, fn(i: int) -> P => P { x: i * i, y: 0.0, z: 0 })[2].x);
    let k = 0; for i in 0..100000 { let q = pick(i % 2 == 0)(i); k += q.x; } println(k);
}
"##;
const RESULTS_TEXT: &str = r##"3 2 P { x: 5, y: 2.5, z: -5 }
P { x: 1, y: 3, z: -6 } P { x: -7, y: 0.5, z: 7 } -8
Row { city: "c1!", n: 1 } c2
P { x: -4, y: 0.5, z: 4 } -83
P { x: 9, y: 5, z: -2 } P { x: 4, y: 3.25, z: -1 }
dot
line 5
t2
true Some(Row { city: "c5", n: 5 })
c6?
[Row { city: "c0", n: 0 }, Row { city: "c1", n: 1 }, Row { city: "c2", n: 2 }] 3 [Dot, Line(5), Text("t2")] ["c0.", "c1.", "c2."]
4
-50000
"##;

#[test]
fn a_returned_copy_ends_with_its_original() {
    let head = r#"struct Row { own city: str; n: int; }
fn row(i: int) -> Row { return Row { city: f"c{i}", n: i }; }
fn same(r: Row) -> Row { return r; }
fn fresh(r: Row) -> Row { return row(r.n + 1); }
"#;
    let after = r#"let c = f(r); r.city = "x"; println(c.city);"#;
    let source = format!("{head}fn main() {{ let f = same; let r = row(1); {after} }}");
    memory_audit::rejected("function_result_ends", &source, "E0406", &["may release this part of 'r'"]);
    let source = format!("{head}fn main() {{ let f = fresh; let r = row(1); {after} }}");
    memory_audit::runs("function_result_stays", &source, "c2\n");
    // Either function may be meant, so the result may belong to `r`.
    let source = format!("{head}fn main() {{ let f = fresh; let g = same; let r = row(1); let c = f(r); c.city = \"k\"; g(r); }}");
    memory_audit::rejected("function_result_mixed", &source, "E0406", &["is only a copy"]);
}

/// The struct in the type `fn(int) -> P` lost its module there.
#[test]
fn functions_with_structs_are_elements() {
    backend_audit::check_all("function_elements", r#"
struct P { x: int; }
fn mk(i: int) -> P { return P { x: i }; }
fn get(p: P) -> int { return p.x; }
fn main() {
    let v: *Vec<fn(int) -> P> = new_vec(); v.push(mk); v.push(fn(i: int) -> P => P { x: i * 2 });
    let m: *Map<str, fn(P) -> int> = new_map(); m["get"] = get;
    for f in v { print(f(5).x, m["get"](f(3)), ""); }
    println(v[1](4).x);
}"#, "5 3 10 6 8\n");
}

/// The assembler backends name a function without a name after the one around
/// it. That of a `test` block has a space, and the assembler refused it.
#[test]
fn tests_have_functions_without_a_name() {
    let dir = TestDir(temp_test_dir("function_in_test"));
    let file = dir.0.join("main.qed");
    fs::write(&file, r#"fn run(f: fn(int) -> int) -> int { return f(20); }
test "in a test" { assert(run(fn(x: int) -> int => x * 2) == 40); }
fn main() { println(run(fn(x: int) -> int => x + 1)); }"#).unwrap();
    for mode in ["c", "asm"] {
        for (command, expected) in [("run", "21"), ("test", "1 passed, 0 failed")] {
            let out = Command::new(env!("CARGO_BIN_EXE_qedc")).arg(command).arg(&file).args(["--backend", mode]).output().unwrap();
            let text = String::from_utf8_lossy(&out.stdout) + String::from_utf8_lossy(&out.stderr);
            assert!(out.status.success() && text.contains(expected), "{mode} {command}: {text}");
        }
    }
}

/// These are in a shared library: their address is only known at run time.
#[test]
fn functions_of_shared_libraries_are_values() {
    backend_audit::check_all("shared_function_values", r#"
extern fn llabs(x: int) -> int;
extern fn strlen(s: str) -> int;
struct Step { run: fn(int) -> int; }
fn apply(f: fn(int) -> int, x: int) -> int { return f(x); }
fn main() {
    let size = strlen;
    let steps = [Step { run: llabs }];
    println(apply(llabs, -2), size("four"), steps[0].run(-7));
}
"#, "2 4 7\n");
}

/// The linker of macOS has no entry in its table for a label that is local to
/// the assembler, so only foreign functions may be looked up there.
#[test]
fn macos_looks_up_only_foreign_functions() {
    let dir = TestDir(temp_test_dir("macos_function_values"));
    let source = "extern fn llabs(x: int) -> int;\nfn twice(x: int) -> int { return x * 2; }\n\
                  fn main() { let fs = [twice, llabs]; println(fs[0](2), fs[1](-3)); }\n";
    fs::write(dir.0.join("main.qed"), source).unwrap();
    for safe in [false, true] {
        let mut command = Command::new(env!("CARGO_BIN_EXE_qedc"));
        command.current_dir(&dir.0).args(["asm", "main.qed", "--target", "arm64-macos"]);
        if safe {
            command.arg("--safe");
        }
        let output = command.output().unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        let text = String::from_utf8(output.stdout).unwrap();
        let looked_up: Vec<&str> = text.lines().filter(|line| line.contains("@GOTPAGE")).map(str::trim).collect();
        let own = if safe { "adrp x0, Lfn_" } else { "adrp x0, _qed_" };
        assert!(text.lines().any(|line| line.trim().starts_with(own) && line.ends_with("@PAGE")), "safe: {safe}");
        assert_eq!(looked_up, ["adrp x0, _llabs@GOTPAGE", "ldr x0, [x0, _llabs@GOTPAGEOFF]"], "safe: {safe}");
    }
}
