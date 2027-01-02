//! Variables of modules that hold memory: `let names: *Vec<str> = new_vec();`.
use super::*;
use backend_audit::check_all;
use qed::sema::global_use::Uses;

const PRELUDE: &str = r#"
import std.vec { Vec };
import std.map { Map };
struct Row { own name: str; own nums: int[]; }
struct Node { own next: *Node; val: int; }
struct View { of: *Row; }
let names: *Vec<str> = new_vec();
let title: str = "start";
let row: Row = Row { name: "r", nums: [1] };
let table: str[] = ["a", "b"];
let head: *Node = null;
let view: View = View { of: null };
let maybe: Option<str> = Option.Some("m");
let rows: *Map<str, Row> = new_map();
fn reset() { names = new_vec(); title = f"t{1}"; row = Row { name: "q", nums: [2] }; table = ["c"]; head = null; maybe = Option.None; }
fn deep() { reset(); }
fn use(s: str) { println(s); }
fn both(s: str) { reset(); println(s); }
fn first() -> str { if names.len > 0 { return names[0]; } return ""; }
fn addv(v: *Vec<str>) { names.push("x"); v.push("y"); }
"#;

fn verify(source: &str, mode: VerifyMode) -> Result<qed::prover::VerificationReport, String> {
    let dir = TestDir(temp_test_dir("globals"));
    let path = dir.0.join("main.qed");
    fs::write(&path, source).unwrap();
    qed::verify_file(&path, mode, true).map_err(|e| e.to_string())
}

const EVERY_KIND: &str = r#"
import std.vec { Vec };
import std.map { Map };
struct Conf { own name: str; level: int; }
enum Last { None, Text(str), Many(int[]) }
let names: *Vec<str> = new_vec();
let title = "start";
let count: int = names.len + 5;
let table: int[] = [1, 2, 3];
let conf: Conf = Conf { name: "x", level: 2 };
let ages: *Map<str, int> = new_map();
let last: Last = Last.None;
let maybe: Option<str> = Option.None;
let f: fn(int) -> int = dbl;
let hits = 0;
fn dbl(n: int) -> int { return n * 2; }
fn add(s: str) { names.push(s.clone()); hits += 1; }
fn reset() { names = new_vec(); title = f"reset{hits}"; }
fn main() {
    add("a"); add("b"); add(f"c{hits}");
    println(names.len, names[2], title, count, table, conf.name, hits);
    reset();
    add("z");
    println(names.len, names[0], title);
    ages["bob"] = 3;
    conf.level += 1; conf.name = f"conf{conf.level}";
    conf = Conf { name: conf.name + "!", level: 9 };
    last = Last.Text(f"last{hits}");
    maybe = Option.Some(f"may{hits}");
    table = [4]; table[0] += 1;
    println(ages["bob"], conf.name, conf.level, table, f(4));
    match last { Last.Text(t) => { println(t); } _ => {} }
    match maybe { Option.Some(t) => { println(t); } Option.None => {} }
    let taken = move names;
    println(taken.len, names == null);
    for x in taken { println(x); }
    names = taken;
    println(names.len);
}
"#;

#[test]
fn variables_hold_every_kind_of_value() {
    check_all("globals_kinds", EVERY_KIND, "3 c2 start 5 [1, 2, 3] x 3\n1 z reset3\n3 conf3! 9 [5] 8\nlast4\nmay4\n1 true\nz\n1\n");
}

#[test]
fn replaced_values_are_freed() {
    let dir = TestDir(temp_test_dir("globals_leaks"));
    fs::write(dir.0.join("main.qed"), EVERY_KIND).unwrap();
    for flags in [&[][..], &["--no-opt"], &["--safe"]] {
        let bin = bin_path(&dir.0, "app");
        let mut build = Command::new(env!("CARGO_BIN_EXE_qedc"));
        let build = build.arg("build").args(flags).arg("main.qed").arg("-o").arg(&bin).current_dir(&dir.0);
        assert!(build.output().unwrap().status.success());
        leaks::assert_no_leaks("globals", &bin);
    }
}

/// Every borrow of what a variable holds ends when a call may replace it.
#[test]
fn borrows_end_with_calls_that_replace_the_value() {
    for code in [
        r#"fn main() { names.push("a"); let s = names[0]; deep(); println(s); }"#,
        r#"fn main() { let s = title; reset(); println(s); }"#,
        r#"fn main() { let s = row.name; reset(); println(s); }"#,
        r#"fn main() { let s = table[0]; reset(); println(s); }"#,
        r#"fn main() { let s = table; reset(); println(s[0]); }"#,
        r#"fn main() { head = new Node { next: null, val: 1 }; let h = head; reset(); println(h.val); }"#,
        r#"fn main() { names.push("a"); both(names[0]); }"#,
        r#"fn main() { both(title); }"#,
        r#"fn main() { names.push("a"); let s = first(); reset(); println(s); }"#,
        r#"fn main() { names.push("a"); for x in names { reset(); println(x); } }"#,
        r#"fn main() { names.push("a"); for x in names { names.push(x); } }"#,
        r#"fn add() { names.push("b"); } fn main() { names.push("a"); for x in names { add(); } }"#,
        r#"fn main() { let f = reset; f(); }"#,
        r#"fn ap(f: fn() -> void) { f(); } fn main() { ap(deep); }"#,
        r#"fn main() { let r = new Node { next: null, val: 1 }; head = r; free(r); }"#,
        r#"fn main() { let h = head; free(h); }"#,
        r#"fn main() { match maybe { Option.Some(t) => { reset(); println(t); } Option.None => {} } }"#,
        r#"fn two(a: str, n: int) { println(a); } fn z() -> int { reset(); return 1; } fn main() { two(title, z()); }"#,
        r#"fn main() { let s = title; defer println(s); reset(); }"#,
        r#"fn eat(own v: *Vec<str>) { } fn main() { eat(names); }"#,
        r#"fn take() -> *Vec<str> { return names; } fn main() { let v = take(); reset(); println(v.len); }"#,
    ] {
        let error = verify(&format!("{PRELUDE}{code}"), VerifyMode::Hybrid).expect_err(code);
        assert!(["E0406", "E0407", "E0408", "E0410"].iter().any(|c| error.contains(c)), "{code}\n{error}");
    }
    // The same without the call that replaces the value.
    for code in [
        r#"fn main() { names.push("a"); let s = names[0]; use(s); println(s, title); }"#,
        r#"fn main() { let s = title.clone(); reset(); println(s); }"#,
        r#"fn main() { names.push("a"); for x in names { use(x); } let v = move names; reset(); println(v.len); }"#,
    ] {
        verify(&format!("{PRELUDE}{code}"), VerifyMode::Hybrid).unwrap_or_else(|e| panic!("{code}\n{e}"));
    }
}

#[test]
fn first_values_need_an_order() {
    for (code, text) in [
        ("let a: *Vec<int> = mk(); let b: *Vec<int> = new_vec(); fn mk() -> *Vec<int> { b.push(1); return new_vec(); } fn main() { }", "the first value of 'a' uses 'b', which has no value yet"),
        ("let a: int = a + 1; fn main() { }", "the first value of 'a' uses 'a'"),
        ("let a = new_vec<int>(); fn main() { }", "the variable 'a' needs a type"),
        ("let t = \"a\"; const C = t; fn main() { }", "'t' is a variable, not a constant"),
    ] {
        let error = verify(&format!("import std.vec {{ Vec }};\n{code}\n"), VerifyMode::Hybrid).expect_err(code);
        assert!(error.contains("E0320") && error.contains(text), "{code}\n{error}");
    }
}

/// `main` imports `left` and `right`, both import `log`, and those two know
/// each other. Every module starts once, after the ones that it imports.
#[test]
fn imported_modules_start_first() {
    let dir = TestDir(temp_test_dir("globals_order"));
    let write = |name: &str, text: &str| fs::write(dir.0.join(name), text).unwrap();
    write("log.qed", "import std.vec { Vec };\nlet lines: *Vec<str> = new_vec();\nfn note(s: str) -> str { lines.push(s.clone()); return s.clone(); }\n");
    write("left.qed", "import log;\nimport right;\nlet name: str = log.note(\"left\");\nlet again: str = log.note(f\"{name}2\");\nfn size() -> int { return name.len; }\n");
    write("right.qed", "import log;\nimport left;\nlet name: str = log.note(\"right\");\nfn both() -> int { return left.size() + name.len; }\n");
    write("main.qed", "import left;\nimport right;\nimport log { lines };\nimport log;\nlet last: str = log.note(f\"{left.name}+{right.name}\");\nfn main() { println(lines.len); for l in lines { println(l); } println(last, right.both()); }\ntest \"starts\" { assert(lines.len == 4); }\n");
    for flags in [&["run"][..], &["run", "--safe"], &["run", "--backend", "asm"]] {
        let run = Command::new(env!("CARGO_BIN_EXE_qedc")).args(flags).arg("main.qed").current_dir(&dir.0).output().unwrap();
        let out = String::from_utf8_lossy(&run.stdout).replace('\r', "");
        assert_eq!(out, "4\nright\nleft\nleft2\nleft+right\nleft+right 9\n", "{flags:?} {run:?}");
    }
    let test = Command::new(env!("CARGO_BIN_EXE_qedc")).args(["test", "main.qed"]).current_dir(&dir.0).output().unwrap();
    assert!(test.status.success(), "{test:?}");
}

const PROOFS: &str = r#"
import std.vec { Vec };
struct Row { own nums: int[]; n: int; }
struct Node { own next: *Node; val: int; }
let row: Row = Row { nums: [1], n: 1 };
let head: *Node = null;
let names: *Vec<int> = new_vec();
let table: int[] = [1];
let word: str = "abc";
fn reset() { row = Row { nums: [2], n: 5 }; word = "x"; table = [1, 2, 3]; }
fn deep() { reset(); }
fn poke() { if head != null { head.val = 7; } names.push(3); }
fn walk() { let h = head; if h != null { h.val = 9; } }
fn calm() { }
"#;

#[test]
fn proofs_forget_what_a_call_may_change() {
    for code in [
        "fn main() { row.n = 2; reset(); prove(row.n == 2); }",
        "fn main() { row.n = 2; deep(); prove(row.n == 2); }",
        "fn main() { row.nums = [1, 2]; deep(); prove(row.nums.len == 2); }",
        "fn main() { let n = row.n; deep(); prove(row.n == n); }",
        "fn main() { table = [1]; deep(); prove(table.len == 1); }",
        "fn main() { word = \"abc\"; deep(); prove(word.len == 3); }",
        "fn main() { row.n = 1; let i = 0; while i < 2 { deep(); i += 1; } prove(row.n == 1); }",
        "fn main() { let h = new Node { next: null, val: 1 }; head = h; walk(); prove(head.val == 1); }",
        // The caller may pass what a variable leads to.
        "fn low(p: *Node) { p.val = 1; poke(); prove(p.val == 1); } fn main() { low(new Node { next: null, val: 1 }); }",
        "fn look(v: *Vec<int>) { let n = v.len; poke(); prove(v.len == n); } fn main() { look(new_vec<int>()); }",
        "fn two(p: *Row) { p.n = 1; row.n = 2; prove(p.n == 1); } fn main() { }",
        "impl Row { fn twist(self) { self.n = 1; row.n = 2; prove(self.n == 1); } } fn main() { row.twist(); }",
        "impl Row { fn twist(self) { self.n = 1; deep(); prove(self.n == 1); } } fn main() { row.twist(); }",
    ] {
        let error = verify(&format!("{PROOFS}{code}\n"), VerifyMode::Strict).expect_err(code);
        assert!(error.contains("E0400"), "{code}\n{error}");
    }
    for code in [
        "fn main() { row.n = 2; prove(row.n == 2); }",
        "fn main() { row.nums = [1, 2]; prove(row.nums.len == 2); }",
        "fn main() { row.n = 2; calm(); prove(row.n == 2); }",
    ] {
        verify(&format!("{PROOFS}{code}\n"), VerifyMode::Strict).unwrap_or_else(|e| panic!("{code}\n{e}"));
    }
}

#[test]
fn the_checker_knows_who_uses_a_variable() {
    let dir = TestDir(temp_test_dir("globals_uses"));
    let path = dir.0.join("main.qed");
    fs::write(&path, r#"
import std.vec { Vec };
let hits = 0;
let step: fn() -> void = count;
let names: *Vec<str> = new_vec();
fn count() { hits += 1; }
fn read() -> int { return hits; }
fn through() -> int { return read() + 1; }
fn indirect(f: fn() -> void) { f(); }
fn size() -> int { return names.len; }
fn pure(n: int) -> int { return n + 1; }
fn guarded(n: int) -> int requires n > hits { return n; }
fn main() { count(); println(through(), size(), pure(1), guarded(9)); indirect(count); }
"#).unwrap();
    let program = qed::syntax::loader::load_program(&path).unwrap();
    let checked = qed::sema::check_program(&program, true).unwrap();
    let uses = Uses::of_program(&checked);
    let of = |name: &str| {
        let func = checked.functions.iter().find(|f| f.name == name).unwrap();
        uses.of(&func.key).values().map(|a| (a.reads, a.writes)).collect::<Vec<_>>()
    };
    assert_eq!(of("pure"), []);
    assert_eq!(of("read"), [(true, false)]);
    assert_eq!(of("through"), [(true, false)]);
    assert_eq!(of("guarded"), [(true, false)]);
    assert_eq!(of("count"), [(true, true)]);
    assert_eq!(of("indirect"), [(true, true)]);
    assert_eq!(of("size"), [(true, true)]);
}

/// Every implementation of an interface may run in a call through it.
#[test]
fn interfaces_and_tuples_use_variables() {
    let head = r#"import std.vec { Vec };
interface Act { fn go(self, n: int) -> int; }
struct A { k: int; }
struct Z { own name: str; }
impl Act for Z { fn go(self, n: int) -> int { self.name = f"z{n}"; return n; } }
let words: *Vec<str> = new_vec();
let held: Act = new Z { name: "a" };
"#;
    let clear = "impl Act for A { fn go(self, n: int) -> int { words.clear(); return n; } }";
    let replace = "impl Act for A { fn go(self, n: int) -> int { held = new A { k: 2 }; return self.k; } }";
    for (methods, body, code) in [
        (clear, "fn main() { words.push(f\"a{1}\"); let s = words[0]; let a: Act = new Z { name: \"\" }; a.go(1); println(s); }", "E0406"),
        (clear, "fn main() { let a: Act = new Z { name: \"\" }; for s in words { println(s); a.go(1); } }", "E0410"),
        (replace, "fn main() { println(held.go(3)); }", "E0406"),
        (replace, "fn main() { let a: Act = new Z { name: \"\" }; let q = held; a.go(1); q.go(2); }", "E0406"),
    ] {
        let error = verify(&format!("{head}{methods}\n{body}"), VerifyMode::Hybrid).expect_err(body);
        assert!(error.contains(code), "{body}\n{error}");
    }
    let keep = "fn f(a: Act) { let k = words.len; a.go(4); prove(words.len == k); }\nfn main() { f(new A { k: 1 }); }";
    let error = verify(&format!("{head}{clear}\n{keep}"), VerifyMode::Strict).expect_err(keep);
    assert!(error.contains("could not be proven"), "{error}");
    let good = r#"impl Act for A { fn go(self, n: int) -> int { return self.k + n; } }
let pair: (str, int) = ("p", 1);
fn turn() { pair = (f"q{pair.1}", pair.1 + 1); }
fn main() {
    println(held.go(3)); held = new A { k: 5 }; println(held.go(3)); held = new Z { name: f"n{1}" };
    turn(); turn(); println(pair.0, pair.1);
}"#;
    check_all("globals_interfaces", &format!("{head}{good}"), "3\n8\nq2 3\n");
}

/// The labels of `--safe` are local to the assembler, and the linker of macOS
/// has no entry in its table for them.
#[test]
fn macos_addresses_variables_directly() {
    let dir = TestDir(temp_test_dir("macos_variables"));
    fs::write(dir.0.join("main.qed"), "let count = 3;\nfn main() { count += 1; println(count); }\n").unwrap();
    for mode in [&["asm", "main.qed", "--target", "arm64-macos"][..], &["asm", "main.qed", "--target", "arm64-macos", "--safe"]] {
        let output = Command::new(env!("CARGO_BIN_EXE_qedc")).current_dir(&dir.0).args(mode).output().unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        let text = String::from_utf8(output.stdout).unwrap();
        assert!(text.contains("__DATA,__data"), "{mode:?}");
        assert!(!text.contains("@GOTPAGE"), "{mode:?}\n{text}");
    }
}
