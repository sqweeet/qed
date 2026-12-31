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
