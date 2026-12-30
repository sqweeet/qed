//! Closures that make, capture and call other closures.

use super::super::memory_audit::rejected;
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

#[test]
fn a_captured_closure_is_called_while_another_replaces_a_string() {
    good("a_captured_closure_is_called_while_another_replaces_a_string", r#"fn main() {
    let s = "a" + "b";
    let f5 = fn(x: int) -> int {
        let i = x;
        let f9 = fn(y: int) -> int { return i + y; };
        let t = "c" + "d";
        let f17 = fn(y: int) -> int { if x > 2 { t = t + "e"; } return f9(y); };
        let n = 0;
        for j in 0..3 { n += f17(10); }
        println(t);
        return n;
    };
    let z = fn(x: int) -> int { return s.len + x; };
    println(f5(3), z(1));
}
"#, "cdeee\n39 3\n");
}

#[test]
fn closures_of_one_type_keep_their_captures_apart() {
    good("closures_of_one_type_keep_their_captures_apart", r#"fn main() {
    let i = 1; let s = "a" + "b"; let t = "q" + "r";
    let f = fn(x: int) -> int => i;
    let g = fn(x: int) -> int { return f(x); };
    let h = fn(x: int) -> int {
        let t = "q" + "r";
        let k = fn(y: int) -> int { s = s + "1"; return t.len; };
        return k(x);
    };
    println(g(1), h(1));
    let change = fn() { s = s + "2"; };
    let show = fn() { println(t); };
    let both = fn() { change(); show(); };
    both(); both();
    println(s);
}
"#, "1 2\nqr\nqr\nab122\n");
}

#[test]
fn a_captured_closure_may_release_what_another_one_reads() {
    let programs = [
        r#"struct H { f: closure() -> void; }
fn main() { let s = "a" + "b"; let t = s; let k = fn() { s = s + "1"; }; let r = fn() { println(t); }; let g = fn() { k(); r(); }; g(); }"#,
        r#"struct H { f: closure() -> void; }
fn main() { let s = "a" + "b"; let t = s; let k = fn() { s = s + "1"; }; let r = fn() { println(t); }; let g = fn() { r(); k(); }; g(); g(); }"#,
        r#"struct H { f: closure() -> void; }
fn main() { let s = "a" + "b"; let t = s; let k = fn() { s = s + "1"; println(t); }; let g = fn() { k(); }; let h = fn() { g(); }; h(); }"#,
        r#"struct H { f: closure() -> void; }
fn main() { let s = "a" + "b"; let t = s; let k = fn() { s = s + "1"; println(t); }; let h = new H { f: k }; let g = fn() { h.f(); }; g(); }"#,
        r#"struct H { f: closure() -> void; }
fn main() { let s = "a" + "b"; let t = s; let k = fn() { s = s + "1"; println(t); }; let g = fn(f: closure() -> void) { f(); f(); }; let h = fn() { g(k); }; h(); }"#,
        r#"fn main() {
    let s = "a" + "b";
    let f = fn(x: int) -> int { s = s + "1"; return x; };
    let g = fn(x: int) -> int { s = s + f"{f(x)},"; return x; };
    println(g(2)); println(s);
}"#,
    ];
    for (index, source) in programs.iter().enumerate() {
        rejected(&format!("inner_release_{index}"), source, "E0406", &["may release"]);
    }
}
