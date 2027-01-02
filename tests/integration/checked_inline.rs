use super::*;

fn run_checked(name: &str, source: &str, code: i32, stdout: &str, message: &str, inlined: &[&str]) {
    let dir = TestDir(temp_test_dir(name));
    let entry = dir.0.join("main.qed");
    fs::write(&entry, source).unwrap();
    for enabled in [false, true] {
        let options = BuildOptions {
            opt: OptConfig { enabled },
            ..Default::default()
        };
        let actual = compile_and_watch(&dir.0, "main.qed", options);
        assert_eq!((actual.0, &*actual.1, &*actual.2), (code, stdout, message), "opt={enabled}");
        for target in [Target::Arm64Macos, Target::X86_64Linux, Target::X86_64Windows] {
            let text = asm(&entry, target, enabled);
            for suffix in inlined {
                let called = text.lines().any(|line| {
                    let s = line.trim();
                    (s.starts_with("bl ") || s.starts_with("call ")) && s.ends_with(suffix)
                });
                assert_eq!(called, !enabled, "{target:?}, {suffix}, opt={enabled}");
            }
        }
    }
}

#[test]
fn checked_calls_preserve_argument_effects_and_short_circuit() {
    let source = r#"fn mark(n: int) -> int { println(n); return n; }
fn empty(a: int, b: int) {}
fn combine(x: int, y: int) -> int
    requires x >= 0
    requires y >= 0
{ println(700); return 10*x + y; }
fn write(x: int)
    requires x >= 0
{ println(800, x); }
fn valid(x: int) -> bool
    requires x >= 0
{ println(900); return true; }
fn main() -> int {
    let a = [1, 2, -3];
    empty(mark(91), mark(92));
    let x = combine(a[mark(0)], a[mark(1)]);
    write(a[mark(1)]);
    let never = a[0] < 0 && valid(a[mark(2)]);
    let yes = a[1] > 0 || valid(a[mark(2)]);
    println(x, never, yes);
    return 0;
}
"#;
    run_checked(
        "checked_effects", source, 0, "91\n92\n0\n1\n700\n1\n800 2\n12 false true\n", "",
        &["__combine", "__write", "__empty"],
    );
}

#[test]
fn checked_vec_calls_trap_after_arguments_and_before_the_store() {
    let source = r#"import std.vec { Vec, new_vec };
fn mark(i: int) -> int { println(i); return i; }
fn mutate(v: *Vec<int>) {
    let a = [0,1];
    let x = v.get(a[mark(0)]);
    v.set(a[mark(0)], x + 2);
    let y = v.get(a[mark(0)]);
    println(y);
    v.set(a[mark(1)], mark(17));
    println(900);
}
fn main() -> int {
    let v = new_vec<int>();
    v.push(40);
    mutate(v);
    return 0;
}
"#;
    run_checked(
        "checked_vec", source, 1,
        "0\n0\n0\n42\n1\n17\n",
        concat!("RUNTIME CONTRACT VIOLATION: precondition ",
                "'idx >= 0 && idx < self.len' of 'vec.Vec<int>.set' failed at main.qed:9\n"),
        &["__int__get", "__int__set", "__release_elem__int"],
    );
}

#[test]
fn checked_call_diagnostics_keep_the_failing_clause_and_output_order() {
    let source = r#"fn mark(n: int) -> int { println(n); return n; }
fn combine(x: int, y: int) -> int
    requires x >= 0
    requires y >= 0
{ println(700); return 10*x + y; }
fn main() -> int {
    let a = [1, -3];
    let x = combine(a[mark(0)], a[mark(1)]);
    println(x);
    return 0;
}
"#;
    let failure = "RUNTIME CONTRACT VIOLATION: precondition 'y >= 0' of 'combine' failed at main.qed:8\n";
    run_checked("checked_clause", source, 1, "0\n1\n", failure, &["__combine"]);

    // All arguments are evaluated before the line is printed.
    let nested = source
        .replace("let x = combine(a[mark(0)], a[mark(1)]);", "println(99, combine(a[0], a[1]));")
        .replace("println(x);", "println(900);");
    run_checked("checked_nested", &nested, 1, "", failure, &[]);
}
