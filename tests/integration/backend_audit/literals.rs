//! Number literals that take their type from the context.

use super::*;

#[test]
fn literals_fit_their_context() {
    check_all("literals", r#"
const NL = '\n';
const HALF: float = 1 / 2.0;
const TOP: u8 = 0xF0;
const LOW = 300 as u8;
struct Item { b: u8; f: float; }
enum Token { Num(float), Byte(u8) }
fn next(b: u8) -> u8 { return b + 1; }
fn half(x: float) -> float { return x / 2; }
fn kind(b: u8) -> str {
    return match b { ' ' => "space", NL => "line", _ => if b >= '0' && b <= '9' { "digit" } else { "other" } };
}
fn show(t: Token) { match t { Token.Num(x) => { println(x); } Token.Byte(b) => { println(b); } } }
fn main() {
    let a: u8[] = ['a', 98, 255];
    a[0] = 65;
    a[1] += 1;
    println(a[0], a[1], next('a'), half(3), a[2] >> 4, a[2] & TOP, LOW);
    println(kind(' '), kind('\n'), kind('7'), kind('x'));
    let item = Item { b: 1, f: 2 };
    item.f *= 3;
    item.f -= 1;
    item.b = if item.f > 4 { 7 } else { 8 };
    let xs: float[] = [1, 2.5, -3];
    let grid: int[][] = [[1, 2], []];
    println(item.b, item.f, xs[0] + xs[1] * 2 - xs[2], 1 - xs[1], grid[1].len, xs[2] < -2, HALF);
    show(Token.Num(3));
    show(Token.Byte('b'));
}
"#, "65 99 98 1.5 15 240 44\nspace line digit other\n7 5 9 -1.5 0 true 0.5\n3\n98\n");
}

#[test]
fn literals_never_lose_their_value() {
    for (name, source, hint) in [
        ("u8 variable", "fn main() { let b: u8 = 300; }", "300 does not fit in 'u8'"),
        ("u8 comparison", "fn main() { let b: u8 = 1; println(b == 256); }", "256 does not fit in 'u8'"),
        ("u8 constant", "const B: u8 = 300; fn main() { println(B); }", "300 does not fit in 'u8'"),
        ("negative u8", "fn main() { let b: u8 = -1; }", "expected 'u8', found 'int'"),
        ("inexact float", "fn main() { let f: float = 9007199254740993; }", "expected 'float', found 'int'"),
        ("variable", "fn main() { let n = 2; println(1.5 * n); }", "found 'float' and 'int'"),
    ] {
        let dir = TestDir(temp_test_dir("literal_errors"));
        fs::write(dir.0.join("main.qed"), source).unwrap();
        let err = qed::verify_file(&dir.0.join("main.qed"), VerifyMode::Hybrid, true).expect_err(name);
        assert_eq!(err.code, "E0301", "{name}");
        assert!(err.message.contains(hint), "{name}: {}", err.message);
    }
}
