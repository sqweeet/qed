//! `fn f(a: int = 1)`: arguments that a call leaves out.

use super::*;

const LIB: &str = r#"
const PORT = 8080;
struct Server { own host: str; port: int; }
fn serve(host: str = "local" , port: int = PORT) -> *Server { return new Server { host: host + "", port: port }; }
"#;

const MAIN: &str = r#"
import "lib.qed" as lib;
import std.option { Option };
enum Mode { Slow, Fast = 7 }
struct P { x: int; }
impl P {
    fn add(self, n: int = 1, twice: bool = false) -> int { self.x += n; if twice { self.x += n; } return self.x; }
}
fn own_it(own s: str = "dflt") -> int { return s.len; }
fn many(a: int, b: float = 2, c: u8 = 'x', m: Mode = Mode.Fast, o: Option<int> = Option.None, p: *P = null, n: int = -3) {
    let t = match o { Option.Some(v) => v, Option.None => 0 };
    println(a, b, c, m as int, t, p == null, n);
}
fn pick<T>(a: T, b: T, first: bool = true) -> T { return if first { a } else { b }; }
fn less(a: int, b: int) -> bool { return a < b; }
fn cmp(a: int, b: int, by: fn(int, int) -> bool = less) -> bool { return by(a, b); }
fn positive(n: int = 5) -> int requires n > 0 { return n; }
fn main() {
    let s = lib.serve();
    println(s.host, s.port, lib.serve("web").port, lib.serve("web", 1).port);
    let p = new P { x: 1 };
    println(p.add(), p.add(2), p.add(2, true));
    println(own_it(), own_it("a" + "b"));
    many(1);
    many(1, 3.5, 'a', Mode.Slow, Option.Some(4), p, 9);
    println(pick(1, 2), pick("a", "b", false), cmp(1, 2), positive());
}
"#;

#[test]
fn calls_fill_in_default_values() {
    let dir = TestDir(temp_test_dir("default_args"));
    fs::write(dir.0.join("lib.qed"), LIB).unwrap();
    fs::write(dir.0.join("main.qed"), MAIN).unwrap();
    for mode in [&["--backend", "c"][..], &["--backend", "asm"], &["--safe"], &["--no-opt"]] {
        let run = Command::new(env!("CARGO_BIN_EXE_qedc")).arg("run").arg(dir.0.join("main.qed")).args(mode).output().unwrap();
        let text = String::from_utf8_lossy(&run.stdout).replace("\r\n", "\n");
        assert_eq!(text, "local 8080 8080 1\n2 4 8\n4 2\n1 2 120 7 0 true -3\n1 3.5 97 0 4 false 9\n1 b true 5\n", "{mode:?}: {}", String::from_utf8_lossy(&run.stderr));
    }
}

#[test]
fn bad_defaults_are_rejected_where_they_are_declared() {
    for (source, code, text) in [
        ("fn f(a: int = 1, b: int) {} fn main() { f(1, 2); }", "E0205", "'b' needs a default value too"),
        ("fn f(a: int = \"x\") {} fn main() { }", "E0301", "its default value is 'str'"),
        ("fn g() -> int { return 1; } fn f(a: int = g()) {} fn main() { }", "E0320", "must be a constant"),
        ("fn f(b: u8 = 300) {} fn main() { }", "E0301", "300 does not fit in 'u8'"),
        ("extern fn puts(s: str = \"x\") -> i32; fn main() { }", "E0205", "no default arguments"),
        ("fn f(a: int, b: int = 1) {} fn main() { f(); }", "E0318", "expects 1 to 2 argument(s), got 0"),
        ("fn f(a: int, b: int = 1) {} fn main() { f(1, 2, 3); }", "E0318", "expects 1 to 2 argument(s), got 3"),
        ("fn f(n: int = 0) requires n > 0 {} fn main() { f(); }", "E0402", "n > 0"),
    ] {
        let dir = TestDir(temp_test_dir("default_arg_errors"));
        fs::write(dir.0.join("main.qed"), source).unwrap();
        let err = qed::verify_file(&dir.0.join("main.qed"), VerifyMode::Hybrid, true).expect_err(source);
        assert_eq!(err.code, code, "{source}: {err}");
        assert!(err.message.contains(text), "{source}: {err}");
    }
}
