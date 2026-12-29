//! `if` and `match` that give a value, and `e?`.

use super::{rejected, runs, runs_with};
use qed::prover::VerifyMode;
use qed::BuildOptions;

const HEAD: &str = r#"
import std.result { Result };
import std.option { Option };
struct Node { v: int, own name: str, own next: *Node }
fn node(v: int) -> *Node { return new Node { v: v, name: f"n{v}", next: null }; }
fn say(v: int) -> int { print(v, ""); return v; }
fn check(v: int) -> Result<int, str> { print("?", v, ""); if v < 0 { return Result.Err(f"bad {v}"); } return Result.Ok(v); }
fn find(v: int) -> Result<*Node, str> { if v < 0 { return Result.Err(f"no {v}"); } return Result.Ok(node(v)); }
fn show(r: Result<int, str>) { match r { Result.Ok(v) => { println("ok", v); } Result.Err(e) => { println("err", e); } } }
"#;

fn good(name: &str, body: &str, expected: &str) {
    let source = format!("{HEAD}{body}");
    runs(name, &source, expected);
    let asm = BuildOptions { codegen: qed::backend::Codegen::Asm, ..Default::default() };
    runs_with(&format!("{name}_asm"), &source, expected, asm);
}

fn bad(name: &str, code: &str, body: &str, parts: &[&str]) {
    rejected(name, &format!("{HEAD}{body}"), code, parts);
}

#[test]
fn branches_give_values() {
    good(
        "value_branches",
        r#"enum Color { Red, Green }
        fn name(c: Color) -> str { return match c { Color.Red => "red", Color.Green => "green" }; }
        fn main() {
            for i in 0..4 {
                let size = if i == 0 { "none" } else if i < 3 { f"few{i}" } else { let s = f"many{i}"; s };
                let n = match i { 0 => 10, 1 => { let k = i + 1; k * k } _ => { if i == 3 { println("last"); } i } };
                println(size, n, name(if i % 2 == 0 { Color.Red } else { Color.Green }));
            }
            let flag = match 2 > 1 { true => 1, false => 0 };
            let a = [1, 2, 3];
            a[if flag == 1 { 2 } else { 0 }] += 5;
            println(1 + if flag > 0 { 10 } else { 20 } * 2, a[2]);
        }"#,
        "none 10 red\nfew1 4 green\nfew2 2 red\nlast\nmany3 3 green\n21 8\n",
    );
    good(
        "value_leaves_loop",
        "fn main() { let t = 0; let i = 0;
            while (if i % 2 == 0 { i < 9 } else { i < 7 }) {
                t += match i { 0 => 100, 1 => { i += 1; continue; } 5 => break, _ => i };
                i += 1;
            }
            println(i, t); }",
        "5 109\n",
    );
    good(
        "value_filled_in_order",
        r#"fn main() {
            let x = 1;
            x = if x > 0 { defer println("deferred", x); x + 10 } else { 3 };
            let s = "a";
            for i in 0..4 { s = if i == 2 { "b" } else { s + "c" }; }
            println(x, s);
        }"#,
        "deferred 1\n11 bc\n",
    );
}

#[test]
fn branches_own_what_they_give() {
    good(
        "value_owned",
        "fn main() { let t = 0; let kept = node(1);
            for i in 0..6 {
                let own_or_not = if i % 2 == 0 { kept } else { node(9) };
                let made = if i % 2 == 0 { node(i) } else { let q = node(1); q.v = 5; q };
                t += own_or_not.v + made.v;
                kept = if i == 3 { let m = node(i); m.next = move kept; m } else { move kept };
            }
            println(t, kept.v, kept.next.v); }",
        "53 3 1\n",
    );
    bad(
        "value_outlives_branch",
        "E0406",
        "fn main() { let n = if true { let q = node(3); q.next } else { null }; println(n == null); }",
        &["'n' points to freed memory", "'q' went out of scope"],
    );
    bad(
        "value_partly_owned",
        "E0406",
        "fn eat(own n: *Node) -> int { return n.v; }
         fn main() { let a = node(1); println(eat(if a.v > 0 { a } else { node(2) }), a.v); }",
        &["this value is borrowed from 'a' and cannot be given to 'eat'"],
    );
    bad(
        "value_partly_returned",
        "E0406",
        "fn pick(a: *Node, b: bool) -> *Node { return if b { a } else { node(2) }; }
         fn main() { let a = node(1); println(pick(a, true).v, a.v); }",
        &["use of moved value 'a'"],
    );
}

#[test]
fn try_returns_early() {
    good(
        "try_payloads",
        r#"fn sum(a: int, b: int) -> Result<int, str> { return Result.Ok(find(a)?.v + find(b)?.name.len); }
        fn linked(v: int) -> Result<*Node, str> { let n = find(v)?; n.next = find(v - 1)?; return Result.Ok(n); }
        fn head(v: int) -> Option<int> { if v == 0 { return Option.None; } return Option.Some(v); }
        fn twice(v: int) -> Option<int> { return Option.Some(head(v)? * 2); }
        fn main() {
            show(sum(1, 20)); show(sum(1, -2)); show(sum(-1, -2));
            for i in 0..3 {
                let r = linked(i);
                match move r { Result.Ok(n) => { println(n.name, n.next.name); } Result.Err(e) => { println(e); } }
                println(match twice(i) { Option.Some(v) => v, Option.None => -1 });
            }
        }"#,
        "ok 4\nerr no -2\nerr no -1\nno -1\n-1\nn1 n0\n2\nn2 n1\n4\n",
    );
    bad(
        "try_takes_the_local",
        "E0406",
        "fn f() -> Result<int, str> { let r = find(1); let n = r?; match r { Result.Ok(m) => { return Result.Ok(m.v + n.v); } Result.Err(e) => { return Result.Ok(0); } } }
         fn main() { show(f()); }",
        &["use of moved value 'r'"],
    );
}

#[test]
fn operands_run_from_left_to_right() {
    good(
        "try_order",
        r#"fn add(a: int, b: int, c: int) -> int { return a * 100 + b * 10 + c; }
        fn f() -> Result<int, str> {
            println(add(say(1), check(2)?, say(3)));
            let a = [0, 0, 0, 0];
            a[say(1)] = check(7)?; a[check(2)?] = say(8); a[say(3)] += check(5)?;
            println(a[1], a[2], a[3]);
            let n = node(1);
            println(n.v + if true { n.v += 5; n.v } else { 0 });
            let both = say(0) > 0 && check(9)? > 0 || check(4)? == 4;
            println(both, f"{say(6)} {check(7)?}");
            let i = 2;
            while check(i)? > 0 { i -= 1; }
            println();
            return Result.Ok(add(say(4), check(-1)?, say(6)));
        }
        fn main() { show(f()); }"#,
        "1 ? 2 3 123\n1 ? 7 ? 2 8 3 ? 5 7 8 5\n7\n0 ? 4 6 ? 7 true 6 7\n? 2 ? 1 ? 0 \n4 ? -1 err bad -1\n",
    );
}

#[test]
fn values_need_every_branch() {
    let main = |body: &str| format!("fn main() {{ let i = 7; {body} }}");
    for (name, code, body, part) in [
        ("value_no_arm", "E0231", "let s = match i { 0 => 1, 1 => 2 };", "gives no value when no arm fits"),
        ("value_no_else", "E0212", "let s = if i > 0 { 1 };", "needs an 'else'"),
        ("value_no_tail", "E0231", "let s = if i > 0 { let q = 1; } else { 2 };", "gives no value"),
        ("value_types", "E0301", "let s = if i > 0 { 1 } else { \"a\" };", "gives 'str', but the other branches give 'int'"),
        ("value_null", "E0301", "let s = if i > 0 { null } else { null };", "no branch tells the type"),
        ("value_contract", "E0310", "while i > 0 invariant (if i > 2 { true } else { true }) { i -= 1; }", "in a contract"),
        ("try_int", "E0324", "let s = i?;", "needs a Result or an Option"),
        ("try_no_result", "E0324", "let s = check(1)?;", "returns 'Result<int, str>' early, but this function returns 'void'"),
        ("try_for_step", "E0324", "for (let k = 0; k < (if i > 2 { 1 } else { 2 }); k += 1) { }", "condition or step of a 'for'"),
    ] {
        bad(name, code, &main(body), &[part]);
    }
}

#[test]
fn values_are_proven() {
    let strict = || BuildOptions { verify_mode: Some(VerifyMode::Strict), ..Default::default() };
    runs_with(
        "value_proof",
        "fn max(a: int, b: int) -> int ensures result >= a && result >= b { return if a > b { a } else { b }; }
         fn at(a: int[], i: int) -> int requires a.len > 0 {
             return a[if i < 0 { 0 } else if i >= a.len { a.len - 1 } else { i }];
         }
         fn main() { println(max(3, 4), at([1, 2, 3], 9)); }",
        "4 3\n",
        strict(),
    );
    rejected(
        "value_disproven",
        "fn max(a: int, b: int) -> int ensures result >= a && result >= b { return if a > b { b } else { a }; }
         fn main() { println(max(3, 4)); }",
        "E0401",
        &["disproven"],
    );
}

/// The statements of a later operand run while an earlier one waits.
#[test]
fn a_variable_goes_to_its_owner_past_early_returns() {
    good(
        "early_returns",
        r#"
enum Tree { Leaf(int), Pair(*Both) }
struct Both { own a: Tree; own b: Tree; }
struct Row { own name: str; n: int; }
fn pair(own a: Tree, own b: Tree) -> Tree { return Tree.Pair(new Both { a: a, b: b }); }
fn leaf(n: int) -> Result<Tree, str> { return Result.Ok(Tree.Leaf(check(n)?)); }
fn chain(n: int) -> Result<Tree, str> {
    let left = leaf(0)?;
    let i = 1;
    while i <= 2 { left = pair(left, leaf(i * n)?); i += 1; }
    return Result.Ok(left);
}
fn size(own list: int[], n: int) -> int { return list.len * 10 + n; }
fn keep(own r: Row, n: int) -> str { return f"{r.name}/{r.n}/{n}"; }
fn slices(own list: int[], n: int) -> Result<int, str> { return Result.Ok(size(list, check(n)?)); }
fn branch(own list: int[]) -> int { return size(list, if list.len > 1 { 1 } else { 2 }); }
fn rows(n: int) -> Result<str, str> { let r = Row { name: f"r{n}", n: n }; return Result.Ok(keep(r, check(r.n)?)); }
fn main() {
    println(chain(1));
    println(chain(-1));
    println(slices([1, 2], 3), slices([1], -3), branch([1]));
    println(rows(4), rows(-4));
}"#,
        "? 0 ? 1 ? 2 Ok(Pair(Both { a: Pair(Both { a: Leaf(0), b: Leaf(1) }), b: Leaf(2) }))\n\
         ? 0 ? -1 Err(\"bad -1\")\n\
         ? 3 ? -3 Ok(23) Err(\"bad -3\") 12\n\
         ? 4 ? -4 Ok(\"r4/4/4\") Err(\"bad -4\")\n",
    );
    // Later operands that do change the variable.
    good(
        "changed_later",
        r#"
struct Row { own name: str; n: int; }
fn first(n: int, r: Row, m: int) -> int { return n * 100 + r.n * 10 + m; }
fn text(s: str, n: int) -> str { return f"{s}{n}"; }
fn main() {
    let n = 1;
    let r = Row { name: "r", n: 2 };
    println(first(n, r, if r.n > 1 { n = 5; 3 } else { 4 }), n);
    let s = "a";
    println(text(s, if n > 1 { s = "b"; 1 } else { 2 }), s);
}"#,
        "123 5\na1 b\n",
    );
    bad(
        "used_after_it_left",
        "E0406",
        "fn size(own list: int[], n: int) -> int { return list.len + n; }
         fn run() -> Result<int, str> { let l = [1]; let n = size(l, check(1)?); return Result.Ok(n + l.len); }
         fn main() { show(run()); }",
        &["'l'"],
    );
    bad(
        "given_away_twice",
        "E0406",
        "fn size(own list: int[], n: int) -> int { return list.len + n; }
         fn run() -> int { let l = [1]; return size(l, if l.len > 0 { size(l, 1) } else { 2 }); }
         fn main() { println(run()); }",
        &["'l'"],
    );
}
