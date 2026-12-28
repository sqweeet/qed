//! Evaluation order, temporaries and ignored results.

use super::{rejected, runs};

#[test]
#[ignore = "fails until the ownership analysis is rebuilt"]
fn loop_conditions_run_every_time() {
    runs(
        "conditions",
        r#"
import std/vec { Vec, new_vec };
import std.str as s;
fn short(t: str) -> bool { return t.len < 3; }
fn below(i: int, n: int) -> bool requires n * n >= i { return i < n; }
fn main(argc: int, argv: *str) {
    let i = 1;
    while short(f"{i}") { i = i * 10; }
    println(i);
    let at = 0;
    while !s.equals(s.slice("abcde", at, at + 1), "d") { at += 1; }
    println(at);
    let n = argc + 4;
    let k = 0;
    while below(k, n) { k += 1; if k > 50 { break; } }
    println(k);
    let v = new_vec<int>();
    for x in 0..5 { v.push(x); }
    let j = 0;
    while v.get(j) != 3 { j += 1; if j == 2 { continue; } }
    println(j);
}
"#,
        "100\n3\n5\n3\n",
    );
}

#[test]
#[ignore = "fails until the ownership analysis is rebuilt"]
fn operands_run_in_source_order() {
    runs(
        "order",
        r#"
import std/vec { Vec, new_vec };
struct B { x: int; }
struct Pool { data: int[]; }
impl Pool { fn shrink(self) -> int { self.data = make int[1]; return 7; } }
fn show(n: int, b: *B) { println(n, b.x); }
fn per(n: int, b: *B) -> int requires n > 0 { return 100 / n + b.x; }
fn big(s: str) -> bool { println("called", s); return s.len > 100; }
fn main() {
    let v = new_vec<*B>();
    v.push(new B { x: 7 }); v.push(new B { x: 8 });
    show(v.len, v.pop());
    println(per(v.len, v.pop()));
    for i in 0..3 { if i == 1 && big(f"value-{i}") { println("no"); } }
    let p = new Pool { data: make int[100] };
    println(p.data.len + p.shrink(), p.data.len);
}
"#,
        "2 8\n107\ncalled value-1\n107 1\n",
    );
}

#[test]
#[ignore = "fails until the ownership analysis is rebuilt"]
fn an_operand_must_not_release_another() {
    rejected(
        "argument_releases_argument",
        "struct B { x: int; }
         fn eat(own b: *B) -> int { return b.x; }
         fn two(a: *B, n: int) -> int { return a.x + n; }
         fn main() { let b = new B { x: 7 }; println(two(b, eat(move b))); }",
        "E0406",
        &["'b' is released", "before the same expression uses it"],
    );
    let pool = "struct Pool { data: int[]; }
         impl Pool { fn shrink(self) -> int { self.data = make int[1]; return 7; } }
         fn sum(a: int[], k: int) -> int { let t = k; for x in a { t += x; } return t; }\n";
    rejected(
        "argument_releases_slice",
        &format!("{pool}fn main() {{ let p = new Pool {{ data: [1, 2, 3] }}; println(sum(p.data, p.shrink())); }}"),
        "E0406",
        &["'p.data'", "'p'"],
    );
    rejected(
        "value_releases_buffer",
        &format!("{pool}fn main() {{ let p = new Pool {{ data: make int[100] }}; p.data[50] = p.shrink(); println(p.data.len); }}"),
        "E0406",
        &["'p'"],
    );
}

#[test]
#[ignore = "fails until the ownership analysis is rebuilt"]
fn temporaries_and_ignored_results_are_freed() {
    runs(
        "temporaries",
        r#"
import std.str as s;
import std/vec { Vec, new_vec };
struct B { own name: str; x: int; }
fn mk(i: int) -> *B { return new B { name: f"b-{i}", x: i }; }
fn main() {
    let n = 0;
    for i in 0..10 {
        s.concat("a", "b");
        if s.trim("  a ") == "a" { n += 1; }
        n += mk(i).x;
        let t = "x" + s.trim(" y ");
        n += t.len + (f"a{i}" + f"b{i}").len;
        mk(i);
    }
    println(n);
    let v = new_vec<str>();
    v.push("abc"); v.push("def");
    v.pop();
    println(v.pop(), v.len);
    let bytes = (f"abc-{1}") as *u8;
    println(bytes[0]);
}
"#,
        "115\nabc 0\n97\n",
    );
}

#[test]
#[ignore = "fails until the ownership analysis is rebuilt"]
fn slices_own_their_strings() {
    runs(
        "string_slices",
        r#"
struct H { items: str[]; }
fn names() -> str[] { let a = f"alpha-{1}"; let b = f"beta-{2}"; return [a, b, "lit"]; }
fn swap(xs: str[], i: int, j: int) { let t = xs[i]; xs[i] = xs[j]; xs[j] = t; }
fn main() {
    let n = names();
    swap(n, 0, 2);
    for x in n { println(x); }
    let a = make str[3];
    for i in 0..3 { a[i] = f"item-{i}"; }
    a[0] = a[2];
    println(a[0], a[1], a[2]);
    let h = new H { items: ["q", "r"] };
    h.items[1] = f"{h.items[0]}!";
    println(h.items[1]);
    h.items = names();
    println(h.items[1]);
}
"#,
        "lit\nbeta-2\nalpha-1\nitem-2 item-1 item-2\nq!\nbeta-2\n",
    );
    rejected(
        "string_of_freed_slice",
        "fn main() { let a = [f\"x{1}\"]; let s = a[0]; free(a); println(s); }",
        "E0406",
        &["'s' points to freed memory", "'a' was freed"],
    );
}
