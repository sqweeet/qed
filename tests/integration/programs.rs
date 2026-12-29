//! Problems found by writing large programs (`examples/chess`, `examples/gzip`,
//! `examples/raytracer`), each reduced to a few lines.
use super::*;
use backend_audit::check_all;

/// `make T[h][w]` and `if` as a value run statements first. The variables to
/// the left of them were saved in copies, which cannot own anything.
#[test]
fn an_owner_may_stand_before_a_value_with_statements() {
    check_all("owner_before_value", r#"
enum E<T> { N, S(T) }
struct Row { own c: str; n: int; }
struct P { x: int; y: int; }
impl P { fn bump(self) -> int { self.x += 1; return self.x; } }
struct W { own o: E<int[]>; h: int[][]; }
fn take(own a: int[], n: int) -> int { return a.len * 10 + n; }
fn row(own r: Row, n: int) -> int { return r.c.len + n; }
fn px(p: P, n: int) -> int { return p.x * 100 + n; }
fn add(a: int, b: int, c: int) -> int { return a * 100 + b * 10 + c; }
fn txt(own s: str, n: int) -> str { return s + f"{n}"; }
fn main() {
    let c = true;
    let a = [1, 2];
    println(take(a, if c { println("then"); 3 } else { 4 }));
    let r = Row { c: "abc", n: 1 };
    println(row(r, if c { println("then"); 3 } else { 4 }));
    let p = P { x: 1, y: 2 };
    println(px(p, if c { p.x = 5; 3 } else { 4 }));
    println(px(p, if c { p.bump() } else { 4 }));
    let i = 1;
    println(add(i, if c { i = 2; i } else { 4 }, i));
    println(i + if c { i += 5; i } else { 0 });
    println(i + (if c { if i > 1 { i = 100; 1 } else { 2 } } else { 0 }) + i);
    let s = "a" + "b";
    println(txt(s.clone(), if c { println(s); 3 } else { 4 }));
    println(s);
    let q = [7];
    let w = new W { o: E.S(q), h: make int[2][3] };
    println(w.h.len, w.o);
}
"#, "then\n23\nthen\n6\n103\n506\n122\n9\n108\nab\nab3\nab\n2 S([7])\n");
}
