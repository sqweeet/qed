//! Evaluation order when a call changes what its neighbours read.
use super::*;

/// A method gets the address of an inline struct, so `p.bump()` changes the
/// `p` that is also an operand of the same expression.
#[test]
fn a_method_does_not_change_earlier_operands() {
    check_all("struct_operands", r#"
struct P { x: int; y: int; }
struct H { n: int; p: P; a: int[]; }
enum E { A(int), B }
struct Q { e: E; p: P; }
impl P { fn bump(self, v: int) -> int { self.x += v; return self.x; } }
impl H { fn step(self) -> int { self.n += 1; self.p.x += 10; return self.n; } }
fn two(p: P, n: int, q: P) -> int { return p.x * 10000 + n * 100 + q.x; }
fn three(a: int, b: int, c: int) -> int { return a * 10000 + b * 100 + c; }
fn mk(p: P, n: int) -> P { return P { x: p.x + n, y: p.y }; }
fn show(q: Q) -> int { match q.e { E.A(v) => { return v * 100 + q.p.x; } E.B => { return q.p.x; } } }
fn main() {
    let p = P { x: 1, y: 2 };
    let h = new H { n: 0, p: P { x: 3, y: 4 }, a: [1, 2, 3] };
    println(two(p, p.bump(1), p), two(h.p, h.step(), h.p));
    println(three(h.n, h.step(), h.n), three(h.p.x, h.step(), h.p.x));
    let q = Q { e: E.A(p.bump(1)), p: p };
    let r = Q { e: E.A(p.x), p: mk(p, p.bump(5)) };
    println(show(q), show(r), p.x);
    let l = [p, mk(p, p.bump(1)), p];
    println(l[0].x, l[1].x, l[2].x, p.x + p.bump(1) * 100 + p.x * 10000);
    println(p.x, p.bump(1), p.x, f"{p.x} {p.bump(1)} {p.x}");
    println(h.a[p.bump(1) % 3] + p.x);
}
"#, "\
10202 30113
10202 230333
303 311 8
8 17 9 101009
10 11 11 11 12 12
15
");
}

#[test]
fn a_tail_call_copies_structs_at_their_place() {
    check_all("struct_tail_order", r#"
struct P { x: int; y: int; }
impl P { fn bump(self) -> int { self.x += 10; return self.x; } }
fn after(n: int, x: int, p: P, q: P) -> int {
    if n == 0 { return x * 100000 + p.x * 100 + q.x; }
    return after(n - 1, q.bump(), q, q);
}
fn before(n: int, p: P, x: int, q: P) -> int {
    if n == 0 { return x * 100000 + p.x * 100 + q.x; }
    return before(n - 1, q, q.bump(), q);
}
fn main() {
    println(after(1, 0, P { x: 1, y: 2 }, P { x: 3, y: 2 }));
    println(before(1, P { x: 1, y: 2 }, 0, P { x: 3, y: 2 }));
}
"#, "1301313\n1300313\n");
}
