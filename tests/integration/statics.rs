//! Constant arrays and the variables of modules.
use super::*;
use backend_audit::check_all;
use qed::diagnostics::CompileError;

fn error_of(source: &str) -> CompileError {
    let dir = TestDir(temp_test_dir("statics"));
    let path = dir.0.join("main.qed");
    fs::write(&path, source).unwrap();
    qed::verify_file(&path, VerifyMode::Hybrid, true).expect_err(source)
}

#[test]
fn constant_arrays_live_in_the_program() {
    check_all("const_arrays", r#"
enum Color { Red, Green, Blue }
const TOTAL = PRIMES.len * 10 + PRIMES[1];
const PRIMES = [2, 3, 5];
const BYTES: u8[] = [1, 255];
const HALVES = [1, 2.5];
const WORDS = ["a", "b" + "c"];
const FLAGS = [true, 1 > 2 || !false, false];
const COLORS = [Color.Blue, Color.Red];
const GRID = [[1, 2], [3]];
const NONE: int[] = [];
const SAME = GRID;
const EDGE = [-9223372036854775807 - 1, 9223372036854775807];
fn pick(own_table: bool, other: int[]) -> int[] { return if own_table { PRIMES } else { other }; }
fn main() {
    println(TOTAL, PRIMES, BYTES, HALVES, WORDS);
    println(FLAGS, COLORS, GRID, NONE, SAME[1], EDGE);
    let sum = 0;
    for i, x in PRIMES { sum += i * x + PRIMES[i]; }
    for i in 0..20 { sum += PRIMES[i % PRIMES.len]; }
    println(sum, GRID[1][0], WORDS[1].len, COLORS[0] == Color.Blue, PRIMES == [2, 3, 5]);
    let copy = PRIMES[..];
    copy[0] = 7;
    println(copy, PRIMES, pick(true, copy), pick(false, copy));
    for i in 0..2 { let row = if i == 0 { PRIMES } else { [i] }; println(row); }
}
"#, "33 [2, 3, 5] [1, 255] [1, 2.5] [\"a\", \"bc\"]\n[true, true, false] [Blue, Red] [[1, 2], [3]] [] [3] [-9223372036854775808, 9223372036854775807]\n88 3 2 true true\n[7, 3, 5] [2, 3, 5] [2, 3, 5] [7, 3, 5]\n[2, 3, 5]\n[1]\n");
}

#[test]
fn nobody_changes_or_frees_a_constant_array() {
    for (code, text) in [
        ("A[0] = 3;", "its elements cannot change"),
        ("let b = A; b[0] = 1;", "its elements cannot change"),
        ("let b = G[0]; b[0] = 1;", "its elements cannot change"),
        ("via(A);", "its elements cannot change"),
        ("sort.sort(A);", "its elements cannot change"),
        ("let s = move W[0];", "its elements cannot change"),
        ("first(W);", "its elements cannot change"),
        ("eat(A);", "nobody can own it"),
        ("let s = new S { t: A };", "nobody can own it"),
        ("free(A);", "cannot free this value"),
        ("println(A[2]);", "array index out of bounds"),
        ("N = 2;", "'N' is a constant"),
    ] {
        let error = error_of(&format!(
            "import std.sort as sort;\nconst A = [1, 2]; const G = [[1]]; const W = [\"a\"]; const N = 1;\nstruct S {{ t: int[]; }}\n\
             fn set(a: int[]) {{ if a.len > 0 {{ a[0] = 1; }} }}\nfn via(a: int[]) {{ let b = a; set(b); }}\n\
             fn eat(own a: int[]) {{ }}\nfn first(a: str[]) {{ if a.len > 0 {{ let s = move a[0]; }} }}\nfn main() {{ {code} }}\n"
        ));
        assert!(error.message.contains(text), "{code}\n{error}");
    }
}

#[test]
fn modules_have_variables() {
    let dir = TestDir(temp_test_dir("module_variables"));
    fs::write(dir.0.join("config.qed"), r#"
enum Mode { Fast, Slow }
let level = 0;
let verbose = false;
let mode = Mode.Fast;
let rate = 1.5;
let small: u8 = 254;
fn bump() -> int { level += 1; return level; }
"#).unwrap();
    fs::write(dir.0.join("main.qed"), r#"
import config;
import config { level };
let hits = 1;
fn hit() -> int { hits = 10; return 1; }
fn main() {
    config.bump();
    config.level += 2;
    level *= 10;
    config.verbose = !config.verbose;
    config.mode = config.Mode.Slow;
    config.rate *= 2;
    config.small += 3;
    println(level, config.level, config.verbose, config.mode, config.rate, config.small);
    hits += hit();
    println(hits, hits + hit(), hit() + hits);
    let bump = config.bump;
    let before = level;
    bump();
    println(before, level);
    let hits = "local";
    println(hits);
}
test "one" { config.level = 3; config.bump(); assert(level == 4); }
"#).unwrap();
    let expected = "30 30 true Slow 3 1\n2 3 11\n30 31\nlocal\n";
    for flags in [&[][..], &["--backend", "asm"], &["--safe"]] {
        let mut run = Command::new(env!("CARGO_BIN_EXE_qedc"));
        let run = run.arg("run").args(flags).arg("main.qed").current_dir(&dir.0).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&run.stdout).replace('\r', ""), expected, "{flags:?} {run:?}");
    }
    let mut test = Command::new(env!("CARGO_BIN_EXE_qedc"));
    let test = test.args(["test", "main.qed"]).current_dir(&dir.0).output().unwrap();
    assert!(test.status.success(), "{test:?}");
}

#[test]
fn calls_change_variables_for_the_prover() {
    let source = |body: &str| format!("let n = 0;\nfn inc() {{ n += 1; }}\nfn main() {{ {body} }}\n");
    let dir = TestDir(temp_test_dir("variable_proofs"));
    let path = dir.0.join("main.qed");
    let verify = |body: &str| {
        fs::write(&path, source(body)).unwrap();
        qed::verify_file(&path, VerifyMode::Strict, true)
    };
    assert!(verify("n = 5; prove(n == 5);").is_ok());
    assert!(verify("n = 5; inc(); prove(n == 5);").is_err());
    assert!(verify("n = 5; let f = inc; f(); prove(n == 5);").is_err());
    assert!(verify("n = 0; while n < 3 { inc(); } prove(n >= 3);").is_ok());
}

#[test]
fn constants_have_fixed_values() {
    for (source, text) in [
        ("let s = \"a\"; fn main() { }", "a variable of a module cannot hold 'str'"),
        ("let n = 1; const M = n + 1; fn main() { }", "'n' is a variable, not a constant"),
        ("const A = B; const B = A; fn main() { }", "the value of 'A' depends on this constant"),
        ("const A = [1, \"x\"]; fn main() { }", "expects 'int', found 'str'"),
        ("const A: u8[] = [256]; fn main() { }", "256 does not fit in 'u8'"),
        ("const A = [1][1]; fn main() { }", "index 1 is outside of the 1 elements"),
        ("const N = 1; let N = 2; fn main() { }", "duplicate const 'N'"),
        ("fn f() -> int { return 1; } const A = [f()]; fn main() { }", "compile-time constant"),
    ] {
        let error = error_of(source);
        assert!(error.message.contains(text), "{source}\n{error}");
    }
}
