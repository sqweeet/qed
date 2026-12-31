//! Memory with zeros holds function values and values of interfaces that nobody
//! has stored. Every use of one stops with a message, strict mode asks for a
//! proof, and a program without such memory has no checks.
use super::backend_audit::modes;
use super::prover_audit::{proves, runs, verify};
use super::*;

const TYPES: &str = r#"
interface Shape { fn area(self) -> int; }
struct Square { side: int; }
struct Circle { r: int; name: str; }
enum Color { Red, Green }
impl Shape for Color { fn area(self) -> int { return match self { Color.Red => 50, Color.Green => 60 }; } }
impl Shape for Square { fn area(self) -> int { return self.side; } }
impl Shape for Circle { fn area(self) -> int { return self.r + self.name.len; } }
struct Both { own shape: Shape; f: fn(int) -> int; n: int; }
struct Named { f: fn(int) -> int; own name: str; }
struct Plain { f: fn(int) -> int; n: int; }
enum Some3 { None = 1, Number(int), Text(str) }
fn twice(x: int) -> int { return x * 2; }
fn call(f: fn(int) -> int) -> int { return f(2); }
fn area_of(s: Shape) -> int { return s.area(); }
fn area_in<T: Shape>(s: T) -> int { return s.area(); }
fn filled<T>(n: int) -> T[] requires n >= 0 { return make T[n]; }
fn say(x: int) -> int { println("say"); return x; }
"#;

const FN: &str = "this function value is empty";
const SHAPE: &str = "this value of 'Shape' is empty: nothing was stored in it yet";

/// The program prints `before` and stops with `message` in every mode. Strict
/// mode refuses it with `code`.
fn stops(name: &str, top: &str, main: &str, c: &str, before: &str, message: &str, code: &str) {
    let source = format!("{top}{TYPES}\nfn main() {{ {main} }}\n");
    let dir = temp_test_dir(&format!("empty_{name}"));
    fs::write(dir.join("main.qed"), &source).unwrap();
    fs::write(dir.join("native.c"), c).unwrap();
    for (mode, mut opts) in modes() {
        if !c.is_empty() {
            opts.extra_c_files = vec![dir.join("native.c")];
        }
        let (status, out) = compile_and_run(&dir, "main.qed", opts);
        let (printed, reason) = out.split_once("RUNTIME CONTRACT VIOLATION: ").unwrap_or((&out, ""));
        assert_eq!((status, printed), (1, before), "{name}, {mode}: {out}");
        assert!(reason.contains(message), "{name}, {mode}: {out}");
    }
    match verify(&source, VerifyMode::Strict) {
        Ok(report) => panic!("{name} was accepted:\n{}", report.format_text(name)),
        Err(error) => assert_eq!(error.code, code, "{name}: {error}"),
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn empty_function_values_stop_the_program() {
    for (name, main) in [
        ("make", "let a = make fn(int) -> int[2]; println(1); println(a[1](2));"),
        ("new", "let a = new fn(int) -> int[2]; println(1); println(a[1](2)); free(a);"),
        ("field", "let a = make Plain[2]; println(1); println(a[1].f(2));"),
        ("tuple", "let a = make (int, fn(int) -> int)[2]; println(1); let (n, f) = a[1]; println(f(n));"),
        ("generic", "let a = filled<fn(int) -> int>(2); println(1); if a.len > 1 { println(call(a[1])); }"),
        ("vec", "let a = make fn(int) -> int[2]; let v = new_vec<fn(int) -> int>(); v.push(a[1]); println(1); println(v[0](2));"),
        ("room", "let v = new_vec<fn(int) -> int>(); v.push(twice); println(1); println(v.data[1](2));"),
        ("map", "let m = new_map<int, fn(int) -> int>(); m[1] = twice; println(1); let n = 0; for i in 0..m.cap { n += m.vals[i](1); } println(n);"),
        ("moved", "let a = [Named { f: twice, name: \"a\" + \"b\" }]; let b = move a[0]; println(b.name.len - 1); println(a[0].f(2));"),
        ("cast", "let a = make int[8]; let p = a.ptr as ptr as *Plain; println(1); println(p.f(2));"),
        ("defer", "let a = make fn(int) -> int[2]; defer println(a[1](1)); println(1);"),
        ("closure", "let a = make fn(int) -> int[2]; println(1); println([1, 2].map(a[1]));"),
    ] {
        stops(name, "", main, "", "1\n", FN, "E0409");
    }
    // The function is read before the arguments run, and a call that does not
    // happen needs nothing.
    let order = "let a = make fn(int) -> int[2]; if a.len > 5 && a[1](1) > 0 { println(9); } println(a[1](say(2)));";
    stops("order", "", order, "", "", FN, "E0409");
    let needs = "fn needs(f: fn(int) -> int, x: int) -> int requires f(x) > 0 { return x; }\n";
    let contract = "let a = make fn(int) -> int[2]; println(1); println(needs(a[1], 3));";
    stops("contract", needs, contract, "", "1\n", FN, "E0409");
    let thread = "let a = make fn() -> int[2]; println(1); let t = thread.spawn(a[1]); println(t.join());";
    stops("thread", "import std.thread;\n", thread, "", "1\n", FN, "E0409");
}

#[test]
fn empty_values_of_interfaces_stop_the_program() {
    for (name, main) in [
        ("method", "let a = make Shape[2]; println(1); println(a[1].area());"),
        ("new", "let a = new Shape[2]; println(1); println(a[1].area()); free(a);"),
        ("field", "let a = make Both[2]; println(1); println(a[1].shape.area());"),
        ("argument", "let a = make Shape[2]; println(1); println(area_of(a[1]));"),
        ("bound", "let a = filled<Shape>(2); println(1); if a.len > 1 { println(area_in(a[1])); }"),
        ("clone", "let a = make Shape[2]; println(1); let b = a[1].clone(); println(b.area());"),
        ("left", "let a = make Shape[2]; let s: Shape = new Square { side: 1 }; println(1); println(a[1] == s);"),
        ("right", "let a = make Shape[2]; let s: Shape = new Square { side: 1 }; println(1); println(s == a[1]);"),
        ("both", "let a = make Shape[2]; println(1); println(a[0] == a[1]);"),
    ] {
        stops(&format!("shape_{name}"), "", main, "", "1\n", SHAPE, "E0409");
    }
    // Printing is there to look at values, as for an enum: `C(?)`.
    let print = "let a = make Shape[2]; a[0] = new Square { side: 3 }; println(a); println(a[1].area());";
    stops("shape_print", "", print, "", "[Square { side: 3 }, Shape(?)]\n", SHAPE, "E0409");
}

/// The payload has the type of a variant that is not there.
#[test]
fn enums_without_a_variant_zero_do_not_read_a_payload() {
    for (name, main, message) in [
        ("plain", "match a[1] { Some3.None => println(9), Some3.Number(n) => println(n), Some3.Text(s) => println(s) }",
            "match on 'Some3' got a value that is not one of its variants"),
        ("inside", "match (a[1], 2) { (Some3.None, _) => println(9), (Some3.Number(n), _) => println(n), (Some3.Text(s), _) => println(s) }",
            "match got a value that is not one of the variants of its enum"),
    ] {
        let main = format!("let a = make Some3[2]; println(1); {main}");
        stops(&format!("enum_{name}"), "", &main, "", "1\n", message, "E0319");
    }
}

#[test]
fn c_code_can_leave_empty_values() {
    let top = "extern fn wipe(p: *Plain);\nextern fn fresh() -> *Plain;\n";
    let c = "#include <stdlib.h>\nvoid wipe(void **p) { p[0] = 0; }\nvoid *fresh(void) { return calloc(4, 8); }\n";
    stops("c_wipe", top, "let p = new Plain { f: twice, n: 1 }; println(p.f(2)); wipe(p); println(p.f(2));", c, "4\n", FN, "E0409");
    stops("c_fresh", top, "let p = fresh(); println(p.n); println(p.f(2));", c, "0\n", FN, "E0409");
}

/// A callback gets the object of the program back as a `ptr`. Nothing says that
/// C has cleared it, and nothing can prove that it has not: the check stays, and
/// the report counts it like an `assert`.
#[test]
fn objects_that_c_only_keeps_are_checked_while_the_program_runs() {
    let top = "extern fn keep_it(object: ptr, back: fn(ptr) -> void);
extern fn turn();
extern fn wipe_it(object: ptr);
fn back(raw: ptr) { let object = raw as *Plain; println(object.f(object.n)); }
";
    let c = "static void *kept; static void (*call)(void *);
void keep_it(void *object, void (*back)(void *)) { kept = object; call = back; }
void turn(void) { call(kept); }
void wipe_it(void **object) { object[0] = 0; }
";
    for (name, end, expected) in [("kept", "turn();", (0, "8\n8\n")), ("wiped", "wipe_it(a as ptr); turn();", (1, "8\n"))] {
        let source = format!("{top}{TYPES}\nfn main() {{ let a = new Plain {{ f: twice, n: 4 }}; keep_it(a as ptr, back); turn(); {end} }}\n");
        let report = verify(&source, VerifyMode::Strict).unwrap_or_else(|e| panic!("{name}: {e}")).format_text(name);
        // One in `back` and one in `call`, which has a function of the same type.
        assert!(report.contains("(2 by assert)") && !report.contains("Q.E.D."), "{name}: {report}");
        let dir = temp_test_dir(&format!("empty_{name}"));
        fs::write(dir.join("main.qed"), &source).unwrap();
        fs::write(dir.join("native.c"), c).unwrap();
        for (mode, mut opts) in modes() {
            opts.extra_c_files = vec![dir.join("native.c")];
            let (status, out) = compile_and_run(&dir, "main.qed", opts);
            let (printed, reason) = out.split_once("RUNTIME CONTRACT VIOLATION: ").unwrap_or((&out, ""));
            assert_eq!((status, printed), expected, "{name}, {mode}: {out}");
            assert_eq!(reason.contains(FN), status == 1, "{name}, {mode}: {out}");
        }
        let _ = fs::remove_dir_all(&dir);
    }
}

/// Nothing is asked of a program that only drops, counts or fills such memory.
#[test]
fn empty_values_that_nobody_uses_are_allowed() {
    runs("empty_dropped", &format!("{TYPES}
fn main() {{
    let a = make Both[3];
    a[1] = Both {{ shape: new Circle {{ r: 1, name: \"x\" + \"y\" }}, f: twice, n: 7 }};
    println(a.len, a[0].n, a[1].n, a[1].f(4), a[1].shape.area());
}}"), "3 0 7 8 3\n");
    proves("empty_unused", "
struct Plain { f: fn(int) -> int; n: int; }
fn twice(x: int) -> int { return x * 2; }
fn main() {
    let a = make Plain[2];
    a[1] = Plain { f: twice, n: 7 };
    println(a.len, a[0].n, a[1].n);
    let maybe = make Option<fn(int) -> bool>[2];
    maybe[1] = Some(fn(x: int) -> bool { return x > 3; });
    for m in maybe { if let Some(f) = m { println(f(4)); } else { println(\"none\"); } }
}", "2 0 7\nnone\ntrue\n");
}

/// `Vec`, `Map`, `Option`, lists and sorting have no empty values, so strict
/// mode accepts them and the program is free of checks.
#[test]
fn programs_without_empty_values_have_no_checks() {
    let source = format!("{TYPES}
fn main() {{
    let shapes = new_vec<Shape>();
    shapes.push(new Square {{ side: 4 }});
    shapes.push(Color.Green);
    for s in shapes {{ println(s.area(), s); }}
    let named = new_map<int, Shape>();
    named[1] = new Square {{ side: 7 }};
    println(named[1].area(), named);
    let calls = [twice, call_it, twice];
    calls.sort_by(fn(a: fn(int) -> int, b: fn(int) -> int) -> int {{ return a(1) - b(1); }});
    for f in calls {{ println(f(1)); }}
    let table = new_map<str, fn(int) -> int>();
    table[\"twice\"] = twice;
    for _, f in table {{ println(f(3)); }}
}}
fn call_it(x: int) -> int {{ return x + 9; }}");
    proves("empty_none", &source, "4 Square { side: 4 }\n60 Green\n7 {1: Square { side: 7 }}\n2\n2\n10\n6\n");
    let dir = temp_test_dir("empty_free");
    let entry = dir.join("main.qed");
    fs::write(&entry, &source).unwrap();
    let asm = qed::compile_to_asm_with_opt(
        &entry, Target::host(), VerifyMode::Hybrid, false, &OptConfig { enabled: false }, &ProtectConfig::default(),
    );
    let (asm, ..) = asm.unwrap_or_else(|e| panic!("{e}"));
    assert!(!asm.contains("is empty") && !asm.contains("Shape(?)"), "{asm}");
    let _ = fs::remove_dir_all(&dir);
}

/// The hint names the place that makes the empty value.
#[test]
fn errors_name_the_source_of_an_empty_value() {
    let source = format!("{TYPES}\nfn main() {{\n    let a = make Shape[2];\n    println(a[1].area());\n}}\n");
    let error = verify(&source, VerifyMode::Strict).unwrap_err();
    assert_eq!((error.code, error.span.map(|at| at.line)), ("E0409", Some(source.lines().position(|l| l.contains("make Shape")).unwrap() + 1)));
    assert!(error.hint.as_deref().is_some_and(|hint| hint.contains("`make Shape[...]` fills its elements with zeros")), "{error}");
}
