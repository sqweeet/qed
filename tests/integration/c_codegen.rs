//! What the C text leaves to the C compiler and what it leaves out.
use super::*;

fn c_text(name: &str, source: &str, expected: &str) -> String {
    let dir = TestDir(temp_test_dir(name));
    let entry = dir.0.join("main.qed");
    fs::write(&entry, source).unwrap();
    for enabled in [false, true] {
        let opts = BuildOptions { opt: OptConfig { enabled }, ..Default::default() };
        assert_eq!(compile_and_run(&dir.0, "main.qed", opts), (0, expected.into()), "opt={enabled}");
    }
    qed::compile_to_c(&entry, &BuildOptions::default()).unwrap().0
}

/// The body of the function whose C name ends in `name`.
fn body<'a>(text: &'a str, name: &str) -> &'a str {
    let start = text.find(&format!("{name}(void) {{")).unwrap();
    text[start..].split_once("\n}").unwrap().0
}

#[test]
fn only_functions_that_can_run_reach_c() {
    let text = c_text("c_reach", r#"
import std.map;
fn unused(n: int) -> int { return helper(n); }
fn helper(n: int) -> int { return n + 1; }
fn by_value(n: int) -> int { return deeper(n) * 2; }
fn deeper(n: int) -> int { return n + 3; }
fn in_contract(n: int) -> bool { return n >= 0; }
fn pick(n: int) -> fn(int) -> int { return by_value; }
fn sum(n: int) -> int {
    let s = 0;
    for i in 0..n invariant in_contract(s) { s += i * i % 7; }
    return s;
}
fn main() {
    let f = pick(1);
    defer println("end", deeper(1));
    println(f(4), sum(10));
}
"#, "14 19\nend 4\n");
    for name in ["__pick", "__by_value", "__deeper", "__in_contract", "__sum"] {
        assert!(text.contains(&format!("{name}(")), "{name} is missing");
    }
    for name in ["__unused", "__helper", "map__clear"] {
        assert!(!text.contains(name), "{name} is dead");
    }
}

#[test]
fn memory_is_zeroed_unless_every_field_gets_a_value() {
    let text = c_text("c_filled", r#"
enum Shape { Dot, Box(int), Name(str) }
struct Pair { a: u8, b: bool }
struct All { pair: Pair, own shape: Shape, ok: bool, byte: u8, x: float }
fn all() -> *All {
    return new All { pair: Pair { a: 'q' as u8, b: true }, shape: Shape.Dot, ok: false, byte: 7 as u8, x: 0.5 };
}
fn text(n: int) -> str { return "a" + (if n > 0 { "b" } else { "" }) + "c"; }
fn main() {
    // Freed blocks hold old bytes that the next objects take over.
    for i in 0..50 { let dirty = make int[1 + i % 9]; for j in 0..dirty.len { dirty[j] = -1; } }
    let a = all();
    println(a.pair.a, a.pair.b, a.ok, a.byte, a.x);
    match a.shape { Shape.Dot => println("dot"), Shape.Box(n) => println(n), Shape.Name(s) => println(s) }
    println(text(1), text(0), text(1).len);
}
"#, "113 true false 7 0.5\ndot\nabc ac 3\n");
    assert!(!body(&text, "__all").contains("calloc"), "{}", body(&text, "__all"));
}

#[test]
fn c_functions_known_to_the_compiler_keep_their_meaning() {
    let text = c_text("c_known", r#"
extern fn strlen(s: str) -> int;
extern fn strcmp(a: str, b: str) -> i32;
extern fn memcmp(a: ptr, b: ptr, n: int) -> i32;
extern fn memcpy(dst: ptr, src: ptr, n: int) -> ptr;
extern fn memset(p: ptr, byte: i32, n: int) -> ptr;
fn main() {
    let a = make u8[16];
    memcpy(a.ptr, "hello" as ptr, 5);
    let s = a.ptr as str;
    println(strlen(s), strcmp(s, "hello"), memcmp(a.ptr, "help" as ptr, 3), strcmp(s, "a") > 0);
    a[2] = 0;
    println(strlen(s), strlen("four"), strlen("a\0b"));
    memcpy(null, null, a.len - 16);
    memset(a.ptr, 0, 16);
    println(strlen(s));
}
"#, "5 0 0 true\n2 4 1\n0\n");
    assert!(text.contains("__builtin_strlen") && !text.contains("__builtin_memset"));
}

/// Functions that only a thread, an interface, a drop, a module variable or C
/// calls stay in the program. Two functions that only call each other do not.
#[test]
fn functions_called_from_elsewhere_stay() {
    let source = include_str!("aliasing/reach.qed");
    let expected = include_str!("aliasing/reach.txt").replace("\r\n", "\n");
    super::backend_audit::check_all("c_reach_indirect", source, &expected);
    let text = c_text("c_reach_text", source, &expected);
    assert!(!text.contains("dead"), "{text}");
}

/// Unrolling such a loop only costs registers of the loop around it.
#[test]
fn loops_with_a_variable_step_are_not_unrolled() {
    let text = c_text("c_step", r#"
fn marked(n: int, k: int) -> int {
    let seen = make u8[n];
    let count = 0;
    for i in 0..n step k { seen[i] = 1; }
    for i in 0..n step 3 { seen[i] = 1; }
    for i in 0..n { count += seen[i] as int; }
    return count;
}
fn main() { println(marked(100, 7), marked(1, 1), marked(0, 5), marked(50, 200)); }
"#, "44 1 0 17\n");
    let uses = |text: &str| text.lines().filter(|line| *line == "QED_NO_UNROLL").count();
    assert_eq!(uses(&text), 1, "{text}");
}
