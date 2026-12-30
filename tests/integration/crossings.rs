//! Programs that combine threads, interfaces, narrow numbers, tuples and enums.

use super::backend_audit::check_all;
use super::memory_audit::{rejected, runs};

const HEAD: &str = "import std.option { Option };\nimport std.vec { new_vec, Vec };\nimport std.thread { spawn_with, new_mutex, new_channel, parallel_map, Channel };\n";

fn everywhere(name: &str, body: &str, expected: &str) {
    check_all(name, &format!("{HEAD}{body}"), expected);
}

fn refused(name: &str, code: &str, body: &str) {
    rejected(name, &format!("{HEAD}{body}"), code, &[]);
}

#[test]
fn accounts_behind_a_lock_follow_the_contracts_of_an_interface() {
    let expected = include_str!("crossings/bank.txt").replace("\r\n", "\n");
    check_all("crossings_bank", include_str!("crossings/bank.qed"), &expected);
}

#[test]
fn workers_own_the_filters_they_receive() {
    let expected = include_str!("crossings/pipeline.txt").replace("\r\n", "\n");
    check_all("crossings_pipeline", include_str!("crossings/pipeline.qed"), &expected);
}

#[test]
fn nothing_becomes_an_interface_that_no_type_has() {
    refused("nobody_number", "E0301", "interface G { fn f(self) -> int; }\nfn main() { let g: G = 5; println(g.f()); }");
    refused("nobody_argument", "E0301", "interface G { fn f(self); }\nfn t(g: G) { g.f(); }\nfn main() { t(7); }");
    everywhere(
        "nobody_list",
        "interface G { fn f(self) -> int; }\nfn main() { let v = new_vec<G>(); let w = v.clone(); let o: Option<G> = Option.None; println(w.len, o.is_none()); }",
        "0 true\n",
    );
}

#[test]
fn a_method_of_an_interface_may_name_its_parameters_freely() {
    everywhere(
        "interface_parameter",
        "interface G { fn f(self, __object: int) -> int; }\nstruct A { n: int; }\nimpl G for A { fn f(self, __object: int) -> int { return __object + self.n; } }\nfn main() { let g: G = new A { n: 1 }; println(g.f(41)); }",
        "42\n",
    );
}

#[test]
fn literals_inside_an_argument_take_the_type_the_others_fix() {
    everywhere(
        "inner_literals",
        r#"
fn call<T>(f: fn(T) -> T, x: T) -> T { return f(x); }
fn second<T>(x: T, y: T) -> T { return y; }
fn a(x: Option<i32>) -> Option<i32> { return x; }
fn b(x: (i8, str)) -> (i8, str) { return x; }
fn c(x: i16) -> i16 { return x; }
fn d(x: u8[]) -> u8[] { return x; }
struct Pair<T> { own left: T; own right: T; }
fn main() {
    println(spawn_with(a, Option.Some(5)).join(), call(b, (5, "x")), call(c, 2 + 3));
    println(call(c, if 1 < 2 { 3 } else { 4 }), call(c, -5), call(d, [1, 2])[..]);
    let some: Option<i32> = Option.Some(1);
    println(second(Option.Some(5), some), second(some, Option.Some(6)));
    let p: (i8, f32) = (1, 2.5);
    println(second(Option.None, Option.Some(7)), second(Option.Some(7), Option.None));
    println(new Pair { left: (3, 0.1), right: p }.left);
}
"#,
        "Some(5) (5, \"x\") 5\n3 -5 [1, 2]\nSome(1) Some(6)\nSome(7) None\n(3, 0.1)\n",
    );
}

const JOB: &str = "struct S { own n: str; own l: int[]; }\nstruct R { own a: str; i: int; }\nstruct Q { a: str; i: int; }\nenum E { A(str), B }\nfn make_s() -> *S { return new S { n: f\"q{1}\", l: [1, 2] }; }\n";

#[test]
fn a_thread_returns_copies_of_strings_and_what_it_takes_out() {
    let body = r#"
fn pair(s: *S, i: int) -> (int, str) { return (i, s.n); }
fn some(s: *S, i: int) -> Option<str> { return Option.Some(s.n); }
fn object(s: *S, i: int) -> *R { return new R { a: s.n, i: i }; }
fn row(s: *S, i: int) -> str[] { return [s.n, s.n]; }
fn text(s: str, i: int) -> E { let e = E.A(s); return e; }
fn take(s: *S) -> int[] { return move s.l; }
fn main() {
    let s = make_s();
    let a = parallel_map(2, s, pair);
    let b = parallel_map(1, s, some);
    let c = parallel_map(1, s, object);
    let d = parallel_map(1, s, row);
    let e = parallel_map(1, s.n, text);
    s.n = f"new{2}";
    println(a, b, c, d, e);
    let l = spawn_with(take, s).join();
    l[0] = 3;
    println(l);
}
"#;
    let source = format!("{HEAD}{JOB}{body}");
    let expected = "[(0, \"q1\"), (1, \"q1\")] [Some(\"q1\")] [R { a: \"q1\", i: 0 }] [[\"q1\", \"q1\"]] [A(\"q1\")]\n[3, 2]\n";
    check_all("thread_copies", &source, expected);
    runs("thread_copies", &source, expected);
}

#[test]
fn a_thread_does_not_return_a_part_of_its_argument() {
    for (at, body) in [
        "fn f(s: *S, i: int) -> int[] { return s.l; }",
        "fn f(s: *S, i: int) -> (int[], str) { return (s.l, \"a\"); }",
        "fn f(s: *S, i: int) -> int[] { return move s.l; }",
    ]
    .iter()
    .enumerate()
    {
        let body = format!("{JOB}{body}\nfn main() {{ let r = parallel_map(2, make_s(), f); }}");
        refused(&format!("thread_part{at}"), "E0422", &body);
    }
    let borrowed = "fn f(s: *S, i: int) -> *Q { return new Q { a: s.n, i: i }; }\nfn main() { let r = parallel_map(2, make_s(), f); }";
    refused("thread_borrowed_text", "E0420", &format!("{JOB}{borrowed}"));
}

#[test]
fn a_generic_function_returns_an_enum_of_the_program() {
    everywhere(
        "generic_enum",
        r#"
enum C { Red, Green }
enum D { None, Text(str) }
impl C { fn next(self) -> C { return C.Green; } }
interface G { fn f(self) -> int; }
struct A { n: int; }
impl G for A { fn f(self) -> int { return self.n; } }
struct Box<T> { own v: T; }
fn id<T>(x: T) -> T { return x; }
fn give<T>(own b: *Box<T>) -> T { return move b.v; }
fn list<T>(x: T) -> T[] { return make T[1]; }
fn main() {
    println(id(C.Green), id(C.Red).next(), id(C.Red) == C.Red, list(C.Red));
    println(give(new Box<D> { v: D.Text(f"t{1}") }), f"{id(C.Green)}");
    let g: G = new A { n: 4 };
    println(id(g).f(), match id(C.Red) { C.Red => 1, C.Green => 2 });
}
"#,
        "Green Green true [Red]\nText(\"t1\") Green\n4 1\n",
    );
}

#[test]
fn a_plain_enum_can_lie_in_an_owned_field() {
    everywhere(
        "owned_plain_enum",
        r#"
enum C { Red, Green }
enum Level { Low = 3, High = 9 }
struct Box<T> { own v: T; }
struct Node { own c: C; own next: *Node; }
fn same(c: C) -> C { return c; }
fn give<T>(b: *Box<T>) -> T { return move b.v; }
fn main() {
    println(spawn_with(same, C.Green).join());
    let n = new Node { c: C.Green, next: new Node { c: C.Red, next: null } };
    let k = n.clone();
    k.c = C.Red;
    println(n.c, k.c, k.next.c);
    let old = move n.c;
    println(old, n.c);
    let b = new Box<Level> { v: Level.High };
    println(give(b), b.v);
    let ch: *Channel<C> = new_channel(1);
    ch.send(C.Green);
    println(ch.recv(), new_mutex(C.Green).lock().value);
}
"#,
        "Green\nGreen Red Red\nGreen Red\nHigh High\nSome(Green) Green\n",
    );
}

#[test]
fn a_move_never_leaves_a_number_that_is_no_variant() {
    let head = "enum Level { Low = 3, High = 9 }\nstruct Box { own v: Level; }\n";
    refused("no_empty_level", "E0321", &format!("{head}fn main() {{ let b = new Box {{ v: Level.High }}; let x = move b.v; println(x, b.v); }}"));
}

#[test]
fn a_counterexample_for_an_enum_is_one_of_its_variants() {
    let head = "enum C { Red = 5, Green = 9 }\n";
    for claim in ["result == 5 || result == 9", "result != 7", "result >= 5"] {
        let body = format!("{head}fn f(c: C) -> int ensures {claim} {{ return c as int; }}\nfn main() {{ println(f(C.Red), f(C.Green)); }}");
        everywhere("enum_claim", &body, "5 9\n");
    }
    let wrong = format!("{head}fn f(c: C) -> int ensures result != 9 {{ return c as int; }}\nfn main() {{ println(f(C.Red)); }}");
    rejected("enum_wrong_claim", &wrong, "E0401", &["c = 9, result = 9"]);
}
