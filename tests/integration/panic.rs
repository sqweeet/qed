//! `panic(message)`, and `unwrap` and `expect` on top of it.
use super::backend_audit::{check_all, modes};
use super::prover_audit::{proves, refuses, verify};
use super::*;

/// The program ends with code 1 after `stdout`, and says `stderr`.
fn stops(name: &str, source: &str, stdout: &str, stderr: &str) {
    let dir = TestDir(temp_test_dir(name));
    let entry = dir.0.join("main.qed");
    fs::write(&entry, source).unwrap();
    for (mode, opts) in modes() {
        let bin = bin_path(&dir.0, "app_bin");
        qed::compile_to_binary(&entry, &bin, &opts).unwrap_or_else(|e| panic!("{name}, {mode}: {e}"));
        let run = Command::new(&bin).output().unwrap();
        let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).replace("\r\n", "\n");
        let actual = (run.status.code(), text(&run.stdout), text(&run.stderr));
        assert_eq!(actual, (Some(1), stdout.to_string(), stderr.to_string()), "{name}, {mode}");
    }
}

fn fails(code: &str, source: &str) {
    match verify(source, VerifyMode::Hybrid) {
        Ok(_) => panic!("accepted:\n{source}"),
        Err(error) => assert_eq!(error.code, code, "{source}\n{error}"),
    }
}

#[test]
fn a_panic_prints_its_place_and_keeps_all_output() {
    stops("panic_plain", "fn main() {\n    defer println(\"not run\");\n    print(\"no newline\");\n    let n = 3;\n    if n == 3 {\n        panic(f\"100% %s {n}\");\n    }\n    println(n);\n}\n",
        "no newline", "PANIC (main.qed:6): 100% %s 3\n");
    stops("panic_thread", r#"
import std.thread { spawn };
import std.option { Option };
fn none() -> Option<int> { return None; }
fn main() {
    print("before");
    println(spawn(fn() -> int { return none().unwrap(); }).join());
}
"#, "before", "PANIC (main.qed:7): unwrap of None\n");
    stops("panic_closure", r#"
fn main() {
    let f = fn(x: int) -> int => panic(f"closure {x}");
    println("a");
    println(f(2));
}
"#, "a\n", "PANIC (main.qed:3): closure 2\n");
}

#[test]
fn no_value_is_needed_after_a_panic() {
    stops("panic_flow", r#"
import std.option { Option };
enum Color { Red, Blue }
fn color(c: Color) -> int { match c { Color.Red => { return 1; } Color.Blue => { panic("blue"); } } }
fn nested(a: bool, b: bool) -> int { if a { if b { return 1; } else { panic("b"); } } else { panic("a"); } }
fn first<T>(xs: T[]) -> T { if xs.len == 0 { panic("empty"); } return xs[0]; }
fn some(o: Option<int>) -> int { let Some(v) = o else { panic("nothing"); }; return v; }
fn value(o: Option<int>) -> int {
    let x = match o {
        Some(v) => { if v == 9 { panic("nine") } else { v } }
        None => panic("none"),
    };
    let y = if x == 1 { panic("one"); } else { x + 1 };
    return y;
}
fn main() {
    println(color(Color.Red), nested(true, true), first([4, 5]), some(Some(6)), value(Some(7)));
    println(value(Some(9)));
}
"#, "1 1 4 6 8\n", "PANIC (main.qed:10): nine\n");
}

#[test]
fn the_name_still_belongs_to_the_program() {
    check_all("panic_own", r#"
fn panic(s: str) -> int { println("mine", s); return 3; }
fn main() { panic("x"); println(panic("y")); }
"#, "mine x\nmine y\n3\n");
    check_all("panic_local", r#"
struct P { x: int; }
impl P { fn panic(self) -> int { return self.x; } }
fn run(panic: fn(int) -> int) -> int { return panic(4); }
fn main() {
    let p = P { x: 3 };
    println(p.panic(), run(fn(x: int) -> int => x * 2));
    let panic = fn(s: str) -> int => s.len;
    println(panic("abc"));
}
"#, "3 8\n3\n");
    // This one comes back, so the branch has no value.
    fails("E0231", r#"
fn panic(s: str) { println(s); }
fn f(o: bool) -> int { let v = if o { 1 } else { panic("x"); }; return v; }
fn main() { println(f(true)); }
"#);
}

#[test]
fn a_wrong_panic_is_an_error() {
    fails("E0311", "fn main() { panic(); }");
    fails("E0311", "fn main() { panic(\"a\", \"b\"); }");
    fails("E0311", "fn main() { panic(3); }");
    fails("E0311", "fn main() { let x = 1 + panic(\"a\"); println(x); }");
}

#[test]
fn a_panic_proves_only_what_it_guards() {
    proves("panic_guard", r#"
fn at(xs: int[], i: int) -> int { if i < 0 || i >= xs.len { panic(f"index {i}"); } return xs[i]; }
fn main() {
    let k = xs().len;
    let v = if k == 1 { panic("one") } else { 5 };
    prove(k != 1 && v == 5);
    println(at(xs(), 1), v);
}
fn xs() -> int[] ensures result.len == 2 { return [1, 2]; }
"#, "2 5\n");
    refuses("panic_other_path", "E0400",
        "fn f(x: int) { if x > 5 { panic(\"big\"); } prove(x < 5); }\nfn main() { f(5); }");
    refuses("panic_after_call", "E0400",
        "fn f(x: int) { if x > 5 { panic(\"big\"); } }\nfn main() { let x = 1; f(x); prove(x == 2); }");
    // A proven condition is not evaluated.
    refuses("panic_in_prove", "E0400", r#"
fn absurd() -> int ensures false { panic("absurd"); }
fn main() { let x = 1; prove(absurd() == 7); prove(x == 2); println(x); }
"#);
}

const RESULTS: &str = r#"
import std.option { Option };
import std.result { Result };
enum Error { Missing, Bad(str) }
struct Node { own name: str; }
fn node(i: int) -> Result<*Node, Error> {
    if i == 0 { return Err(Error.Missing); }
    if i < 0 { return Err(Error.Bad("at " + f"{i}")); }
    return Ok(new Node { name: f"n{i}" });
}
fn text(i: int) -> Option<str> { if i == 0 { return None; } return Some(f"t{i}"); }
fn save(i: int) -> Result<void, Error> { if i == 0 { return Err(Error.Missing); } return Ok(); }
"#;

#[test]
fn unwrap_and_expect_take_the_payload() {
    check_all("unwrap_values", &format!(r#"{RESULTS}
fn main() {{
    for i in 1..3 {{
        save(i).unwrap();
        save(i).expect("save");
        println(node(i).unwrap().name, node(i).expect("node").name, text(i).unwrap(), text(i).expect("text"));
    }}
    let kept = node(7);
    let taken = kept.unwrap();
    println(taken.name);
}}
"#), "n1 n1 t1 t1\nn2 n2 t2 t2\nn7\n");
    refuses("unwrap_twice", "E0406",
        &format!("{RESULTS}fn main() {{ let r = node(1); let a = r.unwrap(); let b = r.unwrap(); println(a.name, b.name); }}"));
}

#[test]
fn a_failed_unwrap_names_the_error_and_the_line_of_the_caller() {
    for (call, message) in [
        ("node(0).unwrap().name", "unwrap of Err(Missing)"),
        ("node(-2).unwrap().name", "unwrap of Err(Bad(\"at -2\"))"),
        ("node(-2).expect(\"no \" + \"node\").name", "no node: Bad(\"at -2\")"),
        ("text(0).unwrap()", "unwrap of None"),
        ("text(0).expect(\"no text\")", "no text"),
    ] {
        let line = RESULTS.lines().count() + 3;
        stops("unwrap_fails", &format!("{RESULTS}fn main() {{\n    println(1);\n    println({call});\n}}\n"),
            "1\n", &format!("PANIC (main.qed:{line}): {message}\n"));
    }
    let line = RESULTS.lines().count() + 1;
    stops("unwrap_void", &format!("{RESULTS}fn main() {{ save(0).expect(\"saving\"); }}\n"),
        "", &format!("PANIC (main.qed:{line}): saving: Missing\n"));
}

#[test]
fn every_error_type_has_unwrap() {
    check_all("unwrap_types", r#"
import std.option { Option };
import std.result { Result };
struct Tree { own left: *Tree; n: int; }
fn a() -> Result<int, fn(int) -> int> { return Ok(1); }
fn b() -> Result<int, ptr> { return Ok(2); }
fn c() -> Result<int, int[]> { return Ok(3); }
fn d() -> Result<int, Option<str>> { return Ok(4); }
fn e() -> Result<int, *Tree> { return Ok(5); }
fn f() -> Result<int, (int, str)> { return Ok(6); }
fn main() { println(a().unwrap(), b().unwrap(), c().unwrap(), d().unwrap(), e().unwrap(), f().unwrap()); }
"#, "1 2 3 4 5 6\n");
}
