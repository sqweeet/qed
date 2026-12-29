//! Which place in memory an expression means: receivers, inline elements, and
//! slices that a later part of the same expression replaces.
use super::prover_audit::{proves, refuses, runs, traps, verify};
use super::VerifyMode;

/// The array of the tests below. The prover followed only one name of a struct,
/// so that 1000000 was a proven index of it.
const ARR: &str = "[1, 2, 3, 4, 5, 6]";

#[test]
fn a_method_changes_the_struct_and_not_a_copy() {
    let shared = "
struct P { x: int; y: int; }
struct H { p: P; n: int; }
struct W { p: *P; }
impl P {
    fn set(self, v: int) { self.x = v; }
    fn set_in_loop(self, v: int) { for i in 0..1 { self.x = v; } }
    fn me(self) -> *P { return self; }
    fn keep(self, w: *W) { w.p = self; }
}
";
    let bodies = [
        "let v = P { x: 0, y: 0 }; v.set(1000000); println(arr[v.x]);",
        "let v = H { p: P { x: 0, y: 0 }, n: 1 }; v.p.set_in_loop(1000000); println(arr[v.p.x]);",
        "let v = P { x: 0, y: 0 }; let p = v.me(); p.x = 1; v.x = 1000000; println(arr[p.x]);",
        "let v = P { x: 0, y: 0 }; let w = new W { p: null }; v.keep(w); v.x = 1;
         let q = w.p; if q != null { q.x = 1000000; } println(arr[v.x]);",
    ];
    for body in bodies {
        let main = format!("fn main() {{ let arr = {ARR}; {body} }}");
        refuses("receiver", "E0405", &format!("{shared}{main}"));
    }
    proves("receiver_facts", &format!("{shared}
fn main() {{
    let arr = {ARR};
    let v = H {{ p: P {{ x: 9, y: 1 }}, n: 2 }};
    v.p.set(3);
    println(arr[v.p.x], arr[v.p.y], arr[v.n]);
}}
"), "4 2 3\n");
}

#[test]
fn an_inline_element_is_a_place_that_pointers_can_share() {
    let shared = "
struct P { x: int; y: int; }
struct H { p: P; n: int; }
impl P { fn me(self) -> *P { return self; } fn set(self, v: int) { self.x = v; } }
";
    let bodies = [
        ("a: P[], s: *P", "a[0].x = 1000000;", "let a = [P { x: 0, y: 0 }]; f(a, a.ptr"),
        ("a: P[], s: *P", "a[0].set(1000000);", "let a = [P { x: 0, y: 0 }]; f(a, a.ptr"),
        ("a: H[], s: *P", "a[0].p.x = 1000000;", "let a = [H { p: P { x: 0, y: 0 }, n: 1 }]; f(a, a[0].p.me()"),
        ("a: *P, s: *P", "a[0].x = 1000000;", "let a = new P[3]; f(a, a"),
        ("a: *H, s: *P", "a[0].p.x = 1000000;", "let a = new H { p: P { x: 0, y: 0 }, n: 0 }; f(a, a.p.me()"),
    ];
    for (params, write, call) in bodies {
        let slice = if params.starts_with("a: *") { "" } else { "a.len > 0 && " };
        let source = format!("{shared}
fn f({params}, arr: int[]) requires {slice}arr.len > 5 {{ s.x = 1; {write} println(arr[s.x]); }}
fn main() {{ {call}, {ARR}); }}
");
        refuses("shared_element", "E0405", &source);
        traps("shared_element", &source, "");
    }
    refuses("element_pointer", "E0405", &format!("{shared}
fn main() {{
    let a = [P {{ x: 0, y: 0 }}, P {{ x: 0, y: 0 }}];
    let p = a[0].me();
    p.x = 1;
    a[0].x = 1000000;
    println({ARR}[p.x]);
}}
"));
}

#[test]
fn a_method_with_runtime_checks_still_changes_the_struct() {
    // The memory pass saves the arguments of such a call in temporaries, and
    // the method wrote into the temporary.
    runs("checked_receiver", r#"
struct P { x: int; y: int; }
struct H { p: P; n: int; }
impl P {
    fn set(self, v: int) -> int requires v * v * v < 1000000 && self.x * self.x * self.x < 1000 { self.x = v; return v; }
    fn add(self, o: P) -> int requires o.x * o.x * o.x < 100000 { self.x += o.x; o.x = 0; return self.x; }
}
fn mk(n: int) -> P { return P { x: n, y: n }; }
fn main(argc: int, argv: *str) -> int {
    let v = P { x: 0, y: 0 };
    v.set(argc + 4);
    let a = [P { x: 0, y: 0 }, P { x: 0, y: 0 }];
    a[argc].set(argc + 5);
    let h = new H { p: P { x: 1, y: 1 }, n: 2 };
    h.p.set(argc + 6);
    println(v.x, a[0].x, a[1].x, h.p.x, mk(argc).set(argc + 7));
    println(v.add(v), h.p.add(v), v.x);
    return 0;
}
"#, "5 0 6 7 8\n10 17 10\n");
}

#[test]
fn a_cast_that_is_not_proven_promises_nothing_to_the_caller() {
    // The caller was told that n is 0, 1 or 2, so that `n > 5` never happened
    // and its own index needed no check.
    traps("cast_in_callee", r#"
enum C { A, B, D }
struct S { x: int; }
fn f(s: *S, n: int) { let c = n as C; if n > 5 { s.x = 1000000; } }
fn main(argc: int, argv: *str) -> int {
    let s = new S { x: 0 };
    f(s, argc + 9);
    println([1, 2, 3][s.x]);
    return 0;
}
"#, "");
}

#[test]
fn a_slice_that_the_same_expression_replaces_has_no_known_length() {
    let shared = "
struct K { b: int[]; s: str; }
fn shrink(p: *K) -> int ensures result == 300000 { p.b = [77]; return 300000; }
fn at(a: int[], i: int) -> int requires i >= 0 && i < a.len { return a[i]; }
fn cut(p: *K) -> int { p.s = f\"{p.b.len}\"; return 1; }
fn need(s: str, i: int) -> int requires s.len == 5 { return i; }
fn renew(g: int[][]) -> int ensures result == 300000 { if g.len > 0 { g[0] = [5]; } return 300000; }
";
    let cases = [
        ("E0405", "println(p.b[shrink(p)]);"),
        ("E0402", "println(at(p.b, shrink(p)));"),
        ("E0402", "println(need(p.s, cut(p)));"),
        ("E0405", "let g = make int[][1]; g[0] = make int[400000]; if g[0].len > 300000 { println(g[0][renew(g)]); }"),
    ];
    for (code, body) in cases {
        refuses("replaced_slice", code, &format!("{shared}
fn main() {{ let p = new K {{ b: make int[400000], s: \"abcde\" }}; {body} }}
"));
    }
}

#[test]
fn an_index_with_a_call_is_proven_when_the_slice_stays() {
    proves("index_calls", r#"
struct P { toks: int[]; pos: int; }
impl P {
    fn next(self) -> int
        requires self.pos >= 0 && self.pos < self.toks.len
        ensures result >= 0 && result < self.toks.len
    { let at = self.pos; self.pos = (self.pos + 1) % self.toks.len; return at; }
}
fn clamp(x: int, n: int) -> int
    requires n > 0
    ensures result >= 0 && result < n
{ if x < 0 { return 0; } if x >= n { return n - 1; } return x; }
fn main() {
    let p = new P { toks: [1, 2, 3], pos: 0 };
    println(p.toks[p.next()]);
    let g = [1, 2, 3, 4];
    println(g[clamp(9, g.len)]);
}
"#, "1\n4\n");
}

#[test]
fn shifts_by_constants_and_guarded_counters_are_proven() {
    proves("constant_shift", r#"
const SIZE: int = 1 << 16;
fn main() {
    let a = new u8[1 << 16];
    a[5] = 1 as u8; a[SIZE - 1] = 2 as u8;
    let b = make int[SIZE];
    println(b.len, b[(1 << 4) | 3], a[5] as int, 5 << 62);
}
"#, "65536 0 1 4611686018427387904\n");
    proves("guarded_counter", r#"
fn count(s: str) -> int {
    let b = s as *u8;
    let i = 0; let n = 0;
    while i < s.len && b[i] != (0 as u8) { if b[i] == (32 as u8) { n += 1; } i += 1; }
    return n;
}
fn skip(a: int[], i: int) -> int requires i >= 0 {
    while i < a.len && a[i] == 0 { i += 1; }
    return i;
}
fn main() { println(count("a b c"), skip([0, 0, 3], 0)); }
"#, "2 2\n");
    // The counter overflows and is negative in the second round.
    let wraps = "
fn f(top: int, a: int[]) {
    let i = 0; let n = 0;
    while i <= top && n < 4 { if i < a.len { println(a[i]); } n += 1; i += 9000000000000000000; }
}
fn main() { f(9223372036854775807, make int[10]); }
";
    refuses("counter_overflow", "E0405", wraps);
    traps("counter_overflow", wraps, "0\n");
}

/// Conditions that once took minutes or gigabytes. The work is limited by
/// counts and not by time, so the test only has to end.
#[test]
fn large_conditions_cost_little() {
    let list = |n: usize, item: &dyn Fn(usize) -> String, sep: &str| {
        (0..n).map(item).collect::<Vec<_>>().join(sep)
    };
    let never = format!("
const DEBUG: bool = false;
fn f(x: int, y: int) -> int {{
    {}
    if DEBUG && (x > y || x < 3) {{ println(x); }}
    return x;
}}
fn main() {{ println(f(100, 1)); }}
", list(40, &|i| format!("if x == {} {{ return {i}; }}", i * 3), "\n"));
    let chain = format!("
fn f(x: int) -> bool {{ let p = x > 0; {} if p {{ return x > 3; }} return p; }}
fn main() {{ println(f(3)); }}
", list(40, &|i| format!("p = p == (x > {i});"), " "));
    let wide = format!("
fn f(x: int, y: int) -> int {{
    if {} {{ return 2; }}
    if {} {{ return 1; }}
    return 0;
}}
fn main() {{ println(f(1, 2)); }}
", list(12, &|i| format!("(x != {i} || y != {i})"), " && "), list(40, &|i| format!("(x == {i} && y == {i})"), " || "));
    let pointers = format!("
struct A {{ {} x: int; }}
fn f(a: *A, b: *A, c: *A) {{ a.x = 1; b.x = 2; c.x = 3; }}
fn g(a: *A, b: *A) {{ f(a, b, a); }}
fn main() {{ println(1); }}
", list(20, &|i| format!("p{i}: *A;"), " "));
    for source in [never, chain, wide, pointers] {
        verify(&source, VerifyMode::Hybrid).unwrap_or_else(|e| panic!("{e}"));
    }
}

/// `r.items` kept its old length, so that an index into the empty slice that
/// `move` leaves behind was proven.
#[test]
fn a_moved_field_is_empty() {
    let shared = "
struct Box { own items: int[]; own next: *Box; k: int; }
fn mk(n: int) -> *Box requires n >= 0 { return new Box { items: make int[n], next: null, k: n }; }
fn cut(b: *Box) -> int[] { return move b.items; }
fn need(b: *Box) requires b.items.len > 3 { println(b.items[3]); }
";
    let never = [
        ("E0405", "let r = mk(5); let x = move r.items; println(r.items[3]);"),
        ("E0405", "let r = mk(5); let q = r; let x = move q.items; println(r.items[3]);"),
        ("E0405", "let r = mk(5); let x = cut(r); println(r.items[3]);"),
        ("E0402", "let r = mk(5); need(r); let x = move r.items; need(r);"),
        ("E0409", "let r = mk(5); r.next = mk(2); let x = move r.next; println(r.next.k);"),
    ];
    for (code, body) in never {
        refuses("moved_field", code, &format!("{shared}fn main() {{ {body} }}"));
    }
    traps("moved_in_loop", &format!("{shared}
fn main() {{ let r = mk(5); for i in 0..3 {{ println(r.items[3]); let x = move r.items; }} }}
"), "0\n");
    traps("moved_element", "fn main() { let a = [[1, 2], [3]]; let b = move a[0]; println(b[1], a[0][1]); }", "");
    // The value itself keeps what is known about it.
    proves("moved_value", &format!("{shared}
fn main() {{
    let r = mk(5);
    r.items = make int[8];
    let x = move r.items;
    println(x[7], r.items.len);
}}
"), "0 0\n");
}

/// The caller took any number for the result of a function without `ensures`,
/// and refused programs over a value that the function never returns.
#[test]
fn a_result_without_a_promise_disproves_nothing() {
    let shared = "
struct P { own items: *Vec<int>; own ids: *Vec<int>; }
fn pick(p: *P) -> int { let s = 0; for i in 0..p.ids.len { if p.ids[i] > 90 { s = i; } } return s; }
fn half(x: int) -> int requires x >= 0 { return x / 2; }
fn mk() -> *P { let p = new P { items: new_vec(), ids: new_vec() }; p.items.push(8); p.ids.push(0); return p; }
";
    let body = "let p = mk(); println(p.items[pick(p)], half(pick(p)), p.items[p.ids[0]]);";
    runs("unknown_result", &format!("{shared}fn main() {{ {body} }}"), "8 0 8\n");
    traps("unknown_result_trap", &format!("{shared}fn main() {{ let p = mk(); p.ids[0] = 5; println(p.items[p.ids[0]]); }}"), "");
    // A promise that is too weak for the call still refuses it.
    let weak = "fn low(n: int) -> int ensures result == n - 5 { return n - 5; }";
    refuses("weak_promise", "E0402", &format!("{shared}{weak} fn main() {{ println(half(low(2))); }}"));
}
