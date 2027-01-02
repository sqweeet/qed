//! Inline arrays, `T[16]` in an `extern struct`. The programs and what they
//! print are in `arrays/`; `shared.c` has the same structs in C.
use super::backend_audit::{check_all, modes};
use super::narrow::{check_c, lines};
use super::prover_audit::{proves, verify};
use super::*;

const TYPES: &str = "import std/thread;
extern fn free(p: ptr) -> void;
extern fn poke(p: ptr) -> void;
extern struct P { x: i32; y: i32; }
extern struct Q { k: int; n: int[3]; ps: P[2]; }
fn made() -> Q { return Q { k: 1, n: [1, 2, 3], ps: [P { x: 1, y: 2 }; 2] }; }
";

/// Runs every case as a whole program behind `TYPES`.
fn refused(cases: &[(&str, &str, &str)]) {
    for (source, code, part) in cases {
        let main = if source.contains("fn main") { "" } else { "fn main() {}" };
        let error = verify(&format!("{TYPES}{source}\n{main}\n"), VerifyMode::Hybrid).expect_err(source);
        assert_eq!(error.code, *code, "{source}: {error}");
        assert!(error.to_string().contains(part), "{source}: {error}");
        assert!(!error.to_string().contains("(array.qed"), "{source}: a place in no file: {error}");
    }
}

/// C checks every element, changes some, and compares the offsets.
#[test]
fn the_layout_is_the_one_of_the_c_compiler() {
    check_c("arrays_shared", include_str!("arrays/shared.qed"), include_str!("arrays/shared.c"),
        &lines(include_str!("arrays/shared.txt")));
}

#[test]
fn structs_with_arrays_cross_by_value_with_the_c_backend_only() {
    let dir = temp_test_dir("arrays_value");
    fs::write(dir.join("value.qed"), include_str!("arrays/value.qed")).unwrap();
    fs::write(dir.join("shared.c"), include_str!("arrays/shared.c")).unwrap();
    for (mode, mut opts) in modes() {
        opts.extra_c_files = vec![dir.join("shared.c")];
        if mode.starts_with('c') {
            assert_eq!(compile_and_run(&dir, "value.qed", opts), (0, lines(include_str!("arrays/value.txt"))), "{mode}");
        } else {
            let error = qed::compile_to_binary(&dir.join("value.qed"), &dir.join("refused"), &opts).expect_err(mode);
            assert_eq!(error.code, "E0328", "{mode}: {error}");
        }
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn elements_are_read_changed_copied_and_printed() {
    check_all("arrays_elements", include_str!("arrays/elements.qed"), &lines(include_str!("arrays/elements.txt")));
}

/// A closure that changes an element shares the variable, or it would change
/// its own copy.
#[test]
fn arrays_work_wherever_a_struct_does() {
    check_all("arrays_places", include_str!("arrays/places.qed"), &lines(include_str!("arrays/places.txt")));
}

#[test]
fn a_wrong_index_never_reaches_memory() {
    refused(&[
        ("fn main() { let q = made(); println(q.n[3]); }", "E0402", "i >= 0 && i < 3"),
        ("fn main() { let q = made(); q.n[-1] = 5; }", "E0402", "i >= 0 && i < 3"),
        ("fn main() { let q = made(); q.ps[2].x = 5; }", "E0402", "i >= 0 && i < 2"),
    ]);
    let dir = temp_test_dir("arrays_index");
    for (name, change) in [("read", "println(q.n[i]);"), ("write", "q.n[i] = 4;"), ("part", "q.ps[i].x = 4;"), ("add", "q.n[i] += 4;")] {
        let source = format!("{TYPES}import std/os;\nfn at(q: *Q, i: int) {{ {change} println(\"no\"); }}
fn main() {{ let q = new Q {{ k: 1, n: [1, 2, 3], ps: [P {{ x: 1, y: 2 }}; 2] }}; at(q, os.args().len + 3); }}\n")
            .replace("extern fn poke(p: ptr) -> void;\n", "");
        fs::write(dir.join("main.qed"), source).unwrap();
        for (mode, opts) in modes() {
            let (code, out) = compile_and_run(&dir, "main.qed", opts);
            assert!(code != 0 && !out.contains("no"), "{name}, {mode}: {code} {out}");
        }
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn the_prover_knows_the_length_and_forgets_changed_elements() {
    proves("arrays_length", "extern struct Q { k: int; n: int[3]; }
fn total(q: *Q) -> int { let s = 0; for i in 0..q.n.len { s = s + q.n[i]; } return s; }
fn main() { let q = new Q { k: 4, n: [1, 2, 3] }; prove(q.n.len == 3); println(total(q)); }", "6\n");
    for source in [
        "fn f(q: *Q) -> int requires q != null ensures result == 1 { q.n[0] = 1; q.n[1] = 2; q.n.ptr[0] = 3; return q.n[0]; }",
        "fn f(q: *Q, i: int) -> int requires q != null && i >= 0 && i < 3 ensures result == 1 { q.n[0] = 1; q.n[i] = 2; return q.n[0]; }",
        "fn f(q: *Q, r: *Q) -> int requires q != null && r != null ensures result == 1 { q.n[0] = 1; r.n[0] = 2; return q.n[0]; }",
        "fn f(q: *Q) -> int requires q != null ensures result == 1 { q.n[0] = 1; poke(q.n.ptr as ptr); return q.n[0]; }",
        "fn f(q: *Q) -> int requires q != null ensures result == 1 { q.k = 1; poke(q.n.ptr as ptr); return q.k; }",
        "fn f(q: *Q, r: *Q) -> bool requires q != null && r != null ensures result { q.n = r.n; r.n[1] = 5; return q.n == r.n; }",
    ] {
        let error = verify(&format!("{TYPES}{source}\nfn main() {{}}\n"), VerifyMode::Strict).expect_err(source);
        assert!(["E0401", "E0402"].contains(&error.code), "{source}\n{error}");
    }
}

#[test]
fn the_address_of_an_array_does_not_outlive_the_struct() {
    refused(&[
        ("fn f() -> *int { let q = made(); return q.n.ptr; }", "E0406", "borrowed from local 'q'"),
        ("fn f() { let q = new Q { k: 1, n: [0; 3], ps: [P { x: 1, y: 2 }; 2] }; let p = q.n.ptr; free(q); println(p[0]); }", "E0406", "freed"),
        ("fn f() { let q = new Q { k: 1, n: [0; 3], ps: [P { x: 1, y: 2 }; 2] }; free(q); q.ps[1].x = 1; }", "E0406", "use after free"),
        ("fn f() { let q = new Q { k: 1, n: [0; 3], ps: [P { x: 1, y: 2 }; 2] }; free(q); println(q.n[1]); }", "E0406", "use after free"),
        ("fn f() { let p: *int = null; if true { let q = made(); p = q.n.ptr; } println(p[0]); }", "E0406", "out of scope"),
    ]);
}

#[test]
fn threads_cannot_change_a_shared_array() {
    let run = |body: &str| format!("fn main() {{ let q = made(); thread.parallel_for(0, 9, fn(i: int, end: int) {{ {body} }}); println(q.k); }}");
    refused(&[
        (&run("q.n[1] = i;"), "E0422", "changes what the threads"),
        (&run("q.ps[1].x = 4;"), "E0422", "changes what the threads"),
        (&run("let p = q.n.ptr; p[1] = i;"), "E0422", "changes what the threads"),
    ]);
    verify(&format!("{TYPES}{}", run("println(q.n[1]);")), VerifyMode::Hybrid).unwrap();
}

#[test]
fn the_length_belongs_to_the_type_of_a_field() {
    refused(&[
        ("struct S { x: u8[4]; }", "E0235", "'extern struct'"),
        ("fn f(x: u8[4]) {}", "E0235", "a slice"),
        ("fn f() { let x: u8[4] = [1, 2, 3, 4]; }", "E0235", "a slice"),
        ("extern struct S { x: u8[4][4]; }", "E0235", "put the row into a struct"),
        ("extern struct S { x: u8[4][]; }", "E0235", "element of a slice"),
        ("extern struct S { x: u8[0]; }", "E0235", "1 to 4096"),
        ("extern struct S { x: u8[4097]; }", "E0235", "1 to 4096"),
        ("const N = 4; extern struct S { x: u8[N]; }", "E0235", "a number like 16"),
        ("fn g() -> int { return 1; } fn f() { let x = [g(); 4]; }", "E0235", "give the value a name"),
        ("fn f() { let x = [0; 0]; }", "E0235", "from 1 to 4096"),
        ("fn f() { let x = [[[0; 4096]; 4096]; 4096]; }", "E0235", "too long"),
    ]);
}

#[test]
fn elements_have_to_be_plain_c_values() {
    refused(&[
        ("extern struct S { x: bool[4]; }", "E0301", "use `u8`"),
        ("extern struct S { x: str[4]; }", "E0301", "cannot hold 'str'"),
        ("extern struct S { x: *int[4]; }", "E0301", "cannot hold '*int'"),
        ("extern struct S { x: ptr[4]; }", "E0301", "cannot hold 'ptr'"),
        ("extern struct A { p: *int; } extern struct B { a: A; } extern struct S { x: B[4]; }", "E0301", "cannot hold 'B'"),
        ("enum E { A, B } extern struct S { x: E[4]; }", "E0301", "`i32`"),
        ("struct A { v: int; } extern struct S { x: A[4]; }", "E0301", "`extern struct`"),
        ("extern struct S { x: S[4]; }", "E0301", "infinite size"),
        ("extern struct S<T> { x: T[4]; } fn f(s: *S<str>) {}", "E0301", "cannot hold 'str'"),
    ]);
}

#[test]
fn mistakes_have_a_hint() {
    refused(&[
        ("fn sum(x: int[]) {} fn f() { let q = made(); sum(q.n); }", "E0301", "`data[..]` copies"),
        ("fn f() { let q = Q { k: 1, n: [1, 2], ps: [P { x: 1, y: 2 }; 2] }; }", "E0301", "'int[3]' needs 3 elements, found 2"),
        ("fn f() { made().n[1] = 4; }", "E0301", "temporary copy"),
        ("fn f() { let q = made(); q.n.len = 4; }", "E0313", "cannot be changed"),
        ("fn f() { let q = made(); println(q.n._0); }", "E0313", "no property '_0'"),
        ("fn f() { let q = made(); q.n._0 = 4; }", "E0313", "cannot be changed"),
    ]);
}

/// The value needs temporaries. The nested struct was saved like one more
/// operand, and the write went into that copy.
#[test]
fn a_write_into_a_nested_struct_is_not_lost() {
    check_all("arrays_targets", include_str!("arrays/targets.qed"), &lines(include_str!("arrays/targets.txt")));
    let source = "extern struct C { x: i16; tag: u8; }
extern struct R { id: u8; cells: C[3]; }
extern struct H { rows: R[2]; cell: C; }
fn main() {
    let r = new H { rows: [R { id: 1, cells: [C { x: 1, tag: 1 }; 3] }; 2], cell: C { x: 1, tag: 9 } };
    let a = H { rows: r.rows, cell: C { x: 5, tag: 136 } };
    a.cell.tag = r.rows[1].cells[0].tag;
    println(a.cell);
    a.rows[1].cells[2].tag += r.rows[0].cells[1].tag;
    println(a.rows[1]);
}\n";
    check_all("arrays_nested_target", source, "C { x: 5, tag: 1 }\nR { id: 1, cells: [C { x: 1, tag: 1 }, C { x: 1, tag: 1 }, C { x: 1, tag: 2 }] }\n");
}

/// The parameters of an inner contract are not those of the outer one.
#[test]
fn contracts_read_elements() {
    const TYPES: &str = "import std/os;
extern struct Q { k: int; n: int[3]; }
fn none() -> int { return os.args().len; }
fn first(q: *Q, r: *Q) requires q != null && r != null && r.n[0] == 1 { q.n[0] = 2; }
fn at(q: *Q, i: int, j: int) requires q != null && q.n[i + j] >= 0 { println(\"at\", i + j); }
fn both(q: *Q, i: int) requires q != null && small(q, q.n[i]) { println(\"both\"); }
fn small(r: *Q, i: int) -> bool requires r != null && i >= 0 && i < 3 { return r.n[i] > 0; }
";
    let good = format!("{TYPES}fn main() {{
    let q = new Q {{ k: 1, n: [1, 2, 3] }};
    first(q, q); println(q.n[0]); at(q, none() + 1, none() + 1); both(q, none() + 1);
    let i = none(); while i < 3 invariant i == 3 || small(q, i) {{ i += 1; }}
    println(i);
}}\n");
    check_all("arrays_contracts", &good, "2\nat 2\nboth\n3\n");
    let dir = temp_test_dir("arrays_contracts_stop");
    for call in ["at(q, none() + 2, none() + 1)", "both(q, none() + 2)"] {
        let source = format!("{TYPES}fn main() {{ let q = new Q {{ k: 1, n: [1, 2, 3] }}; {call}; println(\"no\"); }}\n");
        fs::write(dir.join("main.qed"), source).unwrap();
        for (mode, opts) in modes() {
            let (code, out, err) = compile_and_watch(&dir, "main.qed", opts);
            assert!(code != 0 && !out.contains("no\n") && !out.contains("both"), "{call}, {mode}: {code} {out}{err}");
            assert!(err.contains("i >= 0 && i < 3"), "{call}, {mode}: {out}{err}");
        }
    }
    let _ = fs::remove_dir_all(&dir);
}

/// `attempt` contains a wrong index like every other failed check.
#[test]
fn an_attempt_contains_a_wrong_index() {
    let source = "import std.thread { attempt, new_mutex };
import std.result { Result };
import std/os;
extern struct R { x: i32; y: i32; }
extern struct Q { k: int; n: int[3]; rs: R[2]; }
fn main() {
    let z = os.args().len;
    for i in 1..4 {
        let q = Q { k: i, n: [1, 2, 3], rs: [R { x: 1, y: 2 }; 2] };
        match attempt(move fn() -> int { q.n[i] += 5; return q.n[i] + q.rs[i].y as int; }) {
            Ok(n) => { println(\"ok\", n, q.n); } Err(why) => { println(why, q.n); }
        }
    }
    let m = new_mutex(Q { k: 0, n: [0; 3], rs: [R { x: 0, y: 0 }; 2] });
    let c = m.clone();
    match attempt(move fn() -> int { let g = c.lock(); g.value.n[1] = 4; return g.value.n[z + 7]; }) {
        Ok(n) => { println(n); } Err(why) => { println(m.is_poisoned()); }
    }
    m.reset(Q { k: 0, n: [7; 3], rs: [R { x: 0, y: 0 }; 2] });
    println(m.lock().value.n);
}\n";
    let dir = temp_test_dir("arrays_attempt");
    fs::write(dir.join("main.qed"), source).unwrap();
    for (mode, opts) in modes() {
        let exe = dir.join("program");
        qed::compile_to_binary(&dir.join("main.qed"), &exe, &opts).unwrap_or_else(|e| panic!("{mode}: {e}"));
        let done = std::process::Command::new(&exe).output().unwrap();
        let out = String::from_utf8_lossy(&done.stdout);
        let own: Vec<&str> = out.lines().filter(|line| !line.starts_with("RUNTIME")).collect();
        assert_eq!(own.join("\n"), "ok 9 [1, 2, 3]
precondition 'i >= 0 && i < 2' of 'array.R[2].get' failed at main.qed:10 [1, 2, 3]
precondition 'i >= 0 && i < 3' of 'array.int[3].get' failed at main.qed:10 [1, 2, 3]
true\n[7, 7, 7]", "{mode}");
    }
    let _ = fs::remove_dir_all(&dir);
}
