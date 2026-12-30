//! Closures that make, capture and call other closures.

use super::good;

#[test]
fn a_move_closure_inside_another_copies_what_that_one_changed() {
    good("a_move_closure_inside_another_copies_what_that_one_changed", r#"fn numbers() {
    let g = 0;
    let f = move fn() -> int { g += 1; let h = move fn() -> int { g += 10; return g; }; h(); return h(); };
    println(f()); println(f()); println(g);
}
fn makers() {
    let g = 0;
    let f = move fn() -> closure() -> int { g += 1; return move fn() -> int { g += 10; return g; }; };
    let a = f(); let b = f();
    println(a(), a(), b(), g);
}
fn texts() {
    let s = "a" + "b";
    let f = move fn() -> closure() -> str { s = s + "1"; return move fn() -> str { return s + "!"; }; };
    let a = f(); let b = f();
    println(a(), b());
}
fn shared() {
    let s = "a" + "b";
    let f = fn() -> closure() -> str { s = s + "1"; return move fn() -> str { return s + "!"; }; };
    let a = f(); let b = f();
    println(a(), b(), s);
}
fn three() {
    let g = 0;
    let f = move fn() -> int {
        g += 1;
        let h = move fn() -> int { let k = move fn() -> int { g += 5; return g; }; return k() + k() + g; };
        return h() + g;
    };
    println(f(), f());
}
fn main() { numbers(); makers(); texts(); shared(); three(); }
"#, "21\n22\n0\n11 21 12 0\nab1! ab11!\nab1! ab11! ab11\n19 23\n");
}
