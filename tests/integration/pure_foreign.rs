//! What a contract may call in C: by its name only what `std` declares, and
//! from the program itself the functions of `libm` on numbers.
use super::narrow::check_c;
use super::prover_audit::verify;
use super::*;

const WORLD: &str = "import std.str;
struct P { x: int; }
fn one() -> int { return [1][0]; }
";

#[test]
fn a_c_function_of_the_program_is_not_trusted_by_its_name() {
    let cases = [
        ("extern fn access(p: *P) -> int;", "access(p) == 0"),
        ("extern fn strlen(p: *P) -> int;", "strlen(p) >= 0"),
        ("extern \"memcmp\" fn same(a: *P, b: *P, n: int) -> int;", "same(p, p, 8) == 0"),
        ("extern fn sqrt(p: *P) -> float;", "sqrt(p) >= 0.0"),
        ("extern fn floor(x: float, out: *P) -> float;", "floor(1.5, p) >= 0.0"),
        ("extern fn sin(s: str) -> float;", "sin(\"a\") >= 0.0"),
        ("extern fn cos(x: float) -> ptr;", "cos(1.0) != null"),
        ("extern fn mine(x: int) -> int;", "mine(1) == 0"),
        // Its `end` would point into the text of `s`.
        ("extern fn strtod(s: str, end: ptr) -> float;", "strtod(\"1\", null) > 0.0"),
        ("extern fn access(p: *P) -> int;\nfn run(f: fn(*P) -> int, p: *P) -> bool { return f(p) == 0; }", "run(access, p)"),
        // The declaration in `std` does not vouch for the one here.
        ("import std.fs;\nextern fn access(p: *P) -> int;\nfn h(p: *P) -> bool { return access(p) == 0; }", "fs.exists(\"a\") || h(p)"),
        ("", "str.strtod(\"1\", p as ptr) > 0.0"),
        ("fn h(s: str) -> bool { let e = new *u8[1]; str.strtod(s, e as ptr); e[0][0] = 90; return true; }", "h(f\"a{one()}\")"),
    ];
    for (declared, cond) in cases {
        for body in [
            format!("fn f(p: *P) requires {cond} {{ }}\nfn main() {{ f(new P {{ x: 1 }}); }}"),
            format!("fn g(p: *P) -> bool {{ return {cond}; }}\nfn main() {{ let p = new P {{ x: 1 }}; prove(g(p) || true); }}"),
        ] {
            let source = format!("{WORLD}{declared}\n{body}\n");
            let error = verify(&source, VerifyMode::Hybrid).expect_err(&source);
            assert_eq!(error.code, "E0411", "{source}{error}");
        }
    }
}

#[test]
fn functions_on_numbers_and_those_of_std_stay_allowed() {
    let source = format!("import std.fs;\nimport std.math;\n{WORLD}
extern fn sqrt(x: float) -> float;
extern \"fmax\" fn larger(a: float, b: float) -> float;
fn apply(f: fn(float) -> float, x: float) -> float {{ return f(x); }}
fn known(s: str) -> bool {{ return s.contains(\"a\") && s != \"b\" && !fs.exists(s); }}
fn f(x: float, s: str) -> float
    requires sqrt(x) >= 1.0 requires larger(x, 1.0) >= 1.0 requires apply(sqrt, x) >= 1.0
    requires math.floor(x) >= 1.0 requires known(s) requires str.parse_float(\"2.5\").is_ok()
{{ return x; }}
fn main() {{ println(f(4.0 * one() as float, f\"a-no-such-file{{one()}}\")); }}\n");
    check_c("pure_foreign", &source, "", "4\n");
}

const VALUES: &str = "struct R { x: int; }
struct T { y: int; }
struct F { f: fn(*R) -> int; }
struct G { f: fn(*T) -> int; }
struct Deep { a: int; s: *F; }
struct Raw { p: ptr; }
fn see(r: *R) -> int { return r.x; }
fn set(t: *T) -> int { t.y = 7; return 1; }
fn direct(s: *F, r: *R) -> bool { return s.f(r) > 0; }
fn local(s: *F, r: *R) -> bool { let t = s.f; return t(r) > 0; }
fn element(s: *F, r: *R) -> bool { let t = [s.f]; return t[0](r) > 0; }
fn inner(s: *F, r: *R) -> bool { let c = fn(z: *F, q: *R) -> int { let t = z.f; return t(q); }; return c(s, r) > 0; }
";

/// C can put a function of its own wherever it gets a pointer to.
#[test]
fn a_function_value_that_c_may_have_written_is_not_called() {
    let cases = [
        ("extern fn put(n: i32, ...) -> int;", "put(1, s);"),
        ("extern fn put(n: i32, ...) -> int;", "put(1, new Deep { a: 1, s: s });"),
        ("extern fn put(p: ptr);", "put(s as ptr);"),
        ("extern fn put(p: ptr);", "put(s);"),
        ("extern fn put(p: ptr);", "put(new Deep { a: 1, s: s });"),
        ("extern fn put(p: ptr);\nfn pass(p: ptr) { put(p); }", "pass(s);"),
        ("extern fn put(p: *Raw);", "put(new Raw { p: s });"),
        ("extern fn put(p: *Raw);", "let k = new Raw { p: null }; k.p = s; put(k);"),
        ("extern fn put(p: *u8);", "put(s as *u8);"),
        ("extern fn put(p: *F);", "put(s);"),
        ("extern fn put(p: *fn(*R) -> int);", "let l = [see]; put(l.ptr); s.f = l[0];"),
        ("extern fn get() -> ptr;", "s = get() as *F;"),
        ("extern fn get() -> *int;", "s = get() as *F;"),
        ("extern fn each(f: fn(*F) -> int);\nfn one(s: *F) -> int { return 1; }", "each(one);"),
        ("extern fn each(f: fn() -> *F);\nfn one() -> *F { return new F { f: see }; }", "each(one);"),
        // The type of a handle does not name what it leads to.
        ("import std.thread;\nextern fn put(n: i32, ...) -> int;", "put(1, thread.new_mutex(s));"),
        ("import std.thread;\nextern fn put(p: ptr);", "let c = thread.new_channel<*F>(1); put(c);"),
        // No C at all: `set` changes a `T`, and nobody looks for it here.
        ("", "let g = new G { f: set }; s = g as *F;"),
    ];
    for (declared, body) in cases {
        for cond in ["direct(s, r)", "local(s, r)", "element(s, r)", "inner(s, r)", "s.f(r) > 0"] {
            for (contract, checks) in [("requires", ""), ("ensures", ""), ("requires", " || true")] {
                let source = format!(
                    "{VALUES}{declared}\nfn f(s: *F, r: *R) -> int {contract} {cond}{checks} {{ return 1; }}\n\
                     fn main() {{ let s = new F {{ f: see }}; let r = new R {{ x: 1 }}; {body} println(f(s, r)); }}\n"
                );
                let error = verify(&source, VerifyMode::Hybrid).expect_err(&source);
                assert_eq!(error.code, "E0411", "{source}{error}");
            }
        }
    }
}

#[test]
fn a_cast_inside_a_contract_counts_too() {
    let source = format!(
        "{VALUES}extern fn get() -> ptr;\nfn f(k: *Raw, r: *R) -> int requires (k.p as *F).f(r) > 0 {{ return 1; }}\n\
         fn main() {{ println(f(new Raw {{ p: get() }}, new R {{ x: 1 }})); }}\n"
    );
    assert_eq!(verify(&source, VerifyMode::Hybrid).expect_err(&source).code, "E0411");
}

/// C that never gets near a function value of this type changes nothing.
#[test]
fn other_uses_of_c_leave_function_values_alone() {
    let cases = [
        ("", ""),
        ("extern fn printf(f: str, ...) -> i32;", "if r.x == 5 { printf(\"%p\", new T { y: 1 }); }"),
        ("extern fn malloc(n: int) -> ptr;", "let t = malloc(8) as *T; t.y = 1;"),
        (
            "extern fn qsort(p: ptr, n: int, w: int, f: fn(ptr, ptr) -> int);\nfn order(a: ptr, b: ptr) -> int { return (a as *T).y - (b as *T).y; }",
            "let l = [2, 1]; qsort(l.ptr, 2, 8, order);",
        ),
        ("", "let l = [see, see]; let part = l[0..1]; s.f = part[0];"),
        ("import std.vec;\nimport std.map;", "let v = new_vec<*F>(); v.push(new F { f: see }); let m = new_map<int, fn(*R) -> int>(); m[1] = v[0].f; s.f = m[1];"),
        ("import std.thread;", "let m = thread.new_mutex(new F { f: see }); let g = m.lock(); s.f = g.value.f;"),
        ("fn run(c: closure(*R) -> int, r: *R) -> int requires c(r) > 0 { return c(r); }", "s.f = see; run(see, r); run(s.f, r);"),
        (
            "interface Look { fn look(self, r: *R) -> int; }\nimpl Look for F { fn look(self, r: *R) -> int { return self.f(r); } }\n\
             fn show(l: Look, r: *R) -> int requires l.look(r) > 0 { return l.look(r); }",
            "show(s, r); let l: Look = new F { f: see }; show(l, r);",
        ),
    ];
    for (declared, body) in cases {
        let (imports, declared) = if declared.starts_with("import") { (declared, "") } else { ("", declared) };
        let source = format!(
            "{imports}\n{VALUES}{declared}\nfn f(s: *F, r: *R) -> int requires s.f(r) > 0 requires inner(s, r) {{ return 1; }}\n\
             fn main() {{ let s = new F {{ f: see }}; let r = new R {{ x: [1][0] }}; {body} println(f(s, r)); }}\n"
        );
        check_c("pure_values", &source, "", "1\n");
    }
}

/// One declaration says that `remainder` works on numbers, the other that it
/// gets a pointer. Neither the names nor their order decide which one counts.
#[test]
fn a_symbol_with_two_declarations_has_the_rights_of_the_worse_one() {
    let numbers = |name: &str| format!("extern \"remainder\" fn {name}(x: float, y: float) -> float;\n");
    let pointer = |name: &str| format!("extern \"remainder\" fn {name}(p: *P) -> float;\n");
    let cases = [("aa", "zz"), ("zz", "aa")];
    for (good, bad) in cases {
        for declared in [numbers(good) + &pointer(bad), pointer(bad) + &numbers(good)] {
            for cond in [
                format!("{bad}(p) > 0.0"),
                format!("{good}(1.0, 2.0) > 0.0"),
                "by_value(p)".to_string(),
                "by_number()".to_string(),
            ] {
                let source = format!(
                    "{WORLD}{declared}fn by_value(p: *P) -> bool {{ let t = {bad}; return t(p) > 0.0; }}\n\
                     fn by_number() -> bool {{ let t = {good}; return t(1.0, 2.0) > 0.0; }}\n\
                     fn f(p: *P) requires {cond} {{ }}\nfn main() {{ f(new P {{ x: 1 }}); }}\n"
                );
                let error = verify(&source, VerifyMode::Hybrid).expect_err(&source);
                assert_eq!(error.code, "E0411", "{source}{error}");
            }
        }
    }
    let twice = numbers("aa") + &numbers("zz");
    let source = format!("{WORLD}{twice}fn f() requires aa(3.0, 2.0) + zz(3.0, 2.0) < 0.0 {{ println(1); }}\nfn main() {{ f(); }}\n");
    check_c("pure_twice", &source, "", "1\n");
}
