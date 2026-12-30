//! C code can return, store and pass pointers that lead inside of any object
//! it has seen. A proof about a field has to survive a write through them.
use super::prover_audit::refuses;
use super::*;

const PAIR: &str = "struct R { r: u8; g: u8; }\nstruct In { x: int; y: int; }\nstruct Out { inner: In; }\nstruct Q { a: int; b: int; }\n";

/// `f` promises 1, which is wrong if both parameters share memory.
fn overlaps(name: &str, rest: &str) {
    refuses(name, "E0401", &format!("{PAIR}{rest}"));
}

const BYTE: &str = "fn f(c: *R, p: *u8) -> u8 ensures result == 1 { c.r = 1; p[0] = 9; return c.r; }\n";
const WORD: &str = "fn f(c: *Q, p: *int) -> int ensures result == 1 { c.a = 1; p[0] = 9; return c.a; }\n";

#[test]
fn a_pointer_from_c_may_lead_inside_of_an_object() {
    let with = |body: &str, rest: &str| format!("{body}{rest}");
    overlaps("a result", &with(BYTE, "extern fn inside(c: *R) -> *u8;\nfn main() { let a = new R { r: 0, g: 0 }; println(f(a, inside(a))); }"));
    overlaps("a kept pointer", &with(WORD, "extern fn keep(c: *Q);\nextern fn kept() -> *int;\nfn main() { let a = new Q { a: 0, b: 0 }; keep(a); println(f(a, kept())); }"));
    overlaps("behind ptr", &with(BYTE, "extern fn inside(c: ptr) -> *u8;\nfn main() { let a = new R { r: 0, g: 0 }; println(f(a, inside(a as ptr))); }"));
    overlaps("a result as ptr", &with(BYTE, "extern fn inside(c: *R) -> ptr;\nfn main() { let a = new R { r: 0, g: 0 }; println(f(a, inside(a) as *u8)); }"));
    overlaps("a field", &with(WORD, "struct Way { to: *int; }\nextern fn lead(c: *Q, w: *Way);\nfn main() { let a = new Q { a: 0, b: 0 }; let w = new Way { to: null }; lead(a, w); println(f(a, w.to)); }"));
    overlaps("an array of pointers", &with(WORD, "extern fn lead(c: *Q, w: **int);\nfn main() { let a = new Q { a: 0, b: 0 }; let w = new (*int)[1]; lead(a, w); println(f(a, w[0])); }"));
    overlaps("a callback", &with(WORD, "extern fn visit(c: *Q, back: fn(*Q, *int) -> int);\nfn g(c: *Q, p: *int) -> int { return f(c, p); }\nfn main() { visit(new Q { a: 0, b: 0 }, g); }"));
    overlaps("a result of a callback", &with(WORD, "extern fn visit(make_one: fn() -> *Q) -> *int;\nfn one() -> *Q { return new Q { a: 0, b: 0 }; }\nfn main() { let p = visit(one); println(f(one(), p)); }"));
    overlaps("another struct", "fn f(c: *In, p: *Q) -> int ensures result == 1 { c.x = 1; p.a = 9; return c.x; }\nextern fn same(c: *In) -> *Q;\nfn main() { let a = new In { x: 0, y: 0 }; println(f(a, same(a))); }");
    overlaps("two results", "fn f(c: *In, p: *Q) -> int ensures result == 1 { c.x = 1; p.a = 9; return c.x; }\nextern fn one() -> *In;\nextern fn two() -> *Q;\nfn main() { println(f(one(), two())); }");
    overlaps("an inline struct", "fn f(c: *Out, p: *Q) -> int ensures result == 1 { c.inner.x = 1; p.a = 9; return c.inner.x; }\nextern fn same(c: *Out) -> *Q;\nfn main() { let a = new Out { inner: In { x: 0, y: 0 } }; println(f(a, same(a))); }");
    overlaps("a cast around an inline struct", "fn f(c: *Out, p: *Q) -> int ensures result == 1 { c.inner.x = 1; p.a = 9; return c.inner.x; }\nfn main() { let a = new Out { inner: In { x: 0, y: 0 } }; println(f(a, a as *Q)); }");
    overlaps("a text", "fn f(c: *R, s: str) -> int ensures result == 0 requires s.len > 2 { let n = s.len; c.r = 0; return n - s.len; }\nextern fn name(c: *R) -> str;\nfn main() { let a = new R { r: 65, g: 66 }; println(f(a, name(a))); }");
}

#[test]
fn a_pointer_from_c_changes_the_field_at_run_time() {
    let dir = TestDir(temp_test_dir("foreign_pointer"));
    let source = format!("{PAIR}{BYTE}extern fn inside(c: *R) -> *u8;\nfn main() {{ let a = new R {{ r: 0, g: 0 }}; println(f(a, inside(a))); }}");
    fs::write(dir.0.join("main.qed"), source).unwrap();
    fs::write(dir.0.join("inside.c"), "unsigned char *inside(unsigned char *p) { return p; }\n").unwrap();
    let qedc = env!("CARGO_BIN_EXE_qedc");
    let out = Command::new(qedc).current_dir(&dir.0).args(["run", "main.qed", "inside.c"]).output().unwrap();
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stdout).contains("RUNTIME CONTRACT VIOLATION"), "{out:?}");
}
