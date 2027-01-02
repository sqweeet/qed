//! The names that a nested pattern gives, as closures and as whole values see
//! them.
use super::backend_audit::check_all;
use super::prover_audit::proves;

/// The closure took the outer `n`, or found none. A closure that writes made
/// the pattern compare with the outer `n`, and the wrong arm ran.
#[test]
fn closures_see_the_names_of_nested_patterns() {
    check_all("names_in_closures", r#"
fn main() {
    let n = 1;
    match (5, 6) {
        (5, n) => { let g = fn() { n += 1; }; g(); g(); println(n); }
        _ => { println("wrong arm"); }
    }
    match (5, Some(6)) {
        (1..=5, Some(m)) => { let g = fn() -> int { m += 1; return m; }; g(); println(g(), m); }
        _ => { println("wrong arm"); }
    }
    match Some((1, "a")) {
        Some((k, s)) => { let g = fn() { k += 1; s = s + "b"; }; g(); g(); println(k, s); }
        _ => { println("wrong arm"); }
    }
    if let (5, n) = (5, 7) { let g = fn() { n += 1; }; g(); println(n); }
    let Some((5, k)) = Some((5, 8)) else { return; };
    let g = fn() { k += 1; };
    g();
    println(k, n);
}
"#, "8\n8 8\n3 abb\n8\n9 1\n");
}

#[test]
fn a_pattern_inside_of_a_closure_captures_nothing() {
    check_all("names_own_closure", r#"
fn main() {
    let n = 1;
    let z = 3;
    let f = fn() -> int { let r = match (5, 6) { (4, n) => n, (5, n) => n + z, _ => 0 }; return r + n; };
    println(f());
    let g = fn() -> int { return match (5, 6) { (5, n) => { let h = fn() { n += 1; }; h(); h(); n } _ => 0 }; };
    println(g(), n);
    let h = fn(x: int) -> int { return match x { z => 1, _ => 2 }; };
    println(h(3), h(4));
}
"#, "10\n8 1\n1 2\n");
}

/// The compiler stopped with a panic: `match (5, 6)` had no value to name.
#[test]
fn a_name_takes_the_whole_tuple() {
    check_all("names_whole", r#"
fn main() {
    match (5, 6) { (4, _) => { println(0); } w => { println(w.0, w); } }
    match (5, 6) { w => { let g = fn() { w = (w.0 + 1, 1); }; g(); println(w); } }
    let s = "a" + "b";
    match (move s, 1) { ("x", _) => { println(0); } w => { println(w.0); } }
    match Some(6) { Some(5) => { println(0); } w => { println(w); } }
}
"#, "5 (5, 6)\n(6, 1)\nab\nSome(6)\n");
    proves("names_whole_strict", "fn main() { println(match (5, 6) { (4, _) => 0, w => w.1 }); }", "6\n");
}
