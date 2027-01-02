//! Programs from the prover audit. Each one was accepted, rejected or compiled
//! wrongly before its fix, so every test here pins a real defect.
use super::*;

/// The program must print the same output with and without the optimizer.
pub(super) fn runs(name: &str, source: &str, expected: &str) {
    let dir = TestDir(temp_test_dir(name));
    fs::write(dir.0.join("main.qed"), source).unwrap();
    for enabled in [false, true] {
        let opts = BuildOptions { opt: OptConfig { enabled }, ..Default::default() };
        let (code, out) = compile_and_run(&dir.0, "main.qed", opts);
        assert_eq!((code, out.as_str()), (0, expected), "{name}, opt={enabled}");
    }
}

pub(super) fn verify(source: &str, mode: VerifyMode) -> Result<qed::prover::VerificationReport, qed::diagnostics::CompileError> {
    let dir = TestDir(temp_test_dir("prover_audit"));
    fs::write(dir.0.join("main.qed"), source).unwrap();
    qed::verify_file(&dir.0.join("main.qed"), mode, true)
}

/// Strict mode must not accept the program: one of its facts is false.
pub(super) fn refuses(name: &str, code: &str, source: &str) {
    match verify(source, VerifyMode::Strict) {
        Ok(report) => panic!("{name} was accepted:\n{}", report.format_text(name)),
        Err(error) => assert_eq!(error.code, code, "{name}: {error}"),
    }
}

/// Strict mode accepts the program, and it prints what the proofs promise.
pub(super) fn proves(name: &str, source: &str, expected: &str) {
    let report = verify(source, VerifyMode::Strict).unwrap_or_else(|e| panic!("{name}: {e}"));
    assert_eq!(report.runtime_count(), 0, "{name}");
    runs(name, source, expected);
}

/// The default mode compiles the program with a check that stops it.
pub(super) fn traps(name: &str, source: &str, before: &str) {
    let dir = TestDir(temp_test_dir(name));
    fs::write(dir.0.join("main.qed"), source).unwrap();
    for enabled in [false, true] {
        let opts = BuildOptions { opt: OptConfig { enabled }, ..Default::default() };
        let (code, out, err) = compile_and_watch(&dir.0, "main.qed", opts);
        assert_ne!(code, 0, "{name}, opt={enabled}: {out}");
        assert!(err.starts_with("RUNTIME CONTRACT VIOLATION"), "{name}, opt={enabled}: {err}");
        assert_eq!(out, before, "{name}, opt={enabled}");
    }
}

#[test]
fn tail_calls_see_every_read_of_a_rebound_parameter() {
    // The parameters were rebound in an order that overwrote a value still
    // needed by a string length, a format string or an indirect call.
    runs("tco_indirect", r#"
fn dbl(x: int) -> int { return x * 2; }
fn sum(n: int, acc: int, g: fn(int) -> int) -> int {
    if n == 0 { return acc; }
    return sum(n - 1, acc + g(n), g);
}
fn main() { println(sum(4, 0, dbl)); }
"#, "20\n");
    runs("tco_strlen", r#"
fn f(s: str, acc: int, k: int, t: str) -> int {
    if k == 0 { return acc; }
    return f(t, acc + s.len, k - 1, t);
}
fn main() { println(f("abcdefgh", 0, 2, "x")); }
"#, "9\n");
    runs("tco_strbuild", r#"
fn f(n: int, acc: int) -> int {
    if n == 0 { return acc; }
    return f(n / 10, acc + f"{n}".len);
}
fn w(n: int, acc: int) { if n == 0 { println(acc); return; } w(n - 1, acc + f"{n}{acc}".len); }
fn main() { println(f(1234, 0)); w(12, 0); }
"#, "10\n35\n");
    runs("tco_order", r#"
fn inc(x: int) -> int { println("i", x); return x + 1; }
fn a(n: int, m: int, g: fn(int) -> int) -> int { if n >= 5 { return m; } return a(m, g(n), g); }
fn main() { println(a(0, 1, inc)); }
"#, "i 0\ni 1\ni 1\ni 2\ni 2\ni 3\ni 3\ni 4\ni 4\n5\n");
}

#[test]
fn nested_self_calls_are_found_in_every_expression() {
    runs("tco_nested", r#"
fn a(n: int) -> int { if n < 2 { return n; } return f"{a(n - 2)}".len + a(n - 1); }
fn b(n: int, g: fn(int) -> int) -> int { if n < 2 { return n; } return g(b(n - 2, g)) + b(n - 1, g); }
fn dbl(x: int) -> int { return 2 * x + 1; }
fn main() { println(a(9), b(7, dbl)); }
"#, "9 85\n");
}

const POINT: &str = "struct P { x: int; y: int; }\nstruct H { p: P; n: int; }\n";

#[test]
fn copies_of_a_struct_do_not_share_facts() {
    let refused = |name: &str, code: &str, body: &str| refuses(name, code, &format!("{POINT}{body}"));
    refused("copy_local", "E0405", r#"
fn main() {
    let arr = [1, 2, 3];
    let v = P { x: 1000000, y: 2 };
    let w = v;
    w.x = 0;
    println(arr[v.x]);
}
"#);
    refused("copy_into_struct", "E0400", r#"
fn main() {
    let v = P { x: 1, y: 2 };
    let h = H { p: v, n: 1 };
    v.x = 0;
    prove(h.p.x == 0);
}
"#);
    refused("copy_into_field", "E0400", r#"
fn main() {
    let v = P { x: 1, y: 2 };
    let h = new H { p: v, n: 1 };
    h.p = v;
    v.x = 9;
    prove(h.p.x == 9);
}
"#);
    refused("copy_out_of_field", "E0400", r#"
fn main() {
    let h = new H { p: P { x: 1, y: 2 }, n: 1 };
    let v = h.p;
    h.p.x = 9;
    prove(v.x == 9);
}
"#);
    refused("callee_writes_inline", "E0400", r#"
fn set(h: *H) { h.p.x = 77; }
fn main() {
    let h = new H { p: P { x: 1, y: 2 }, n: 0 };
    set(h);
    prove(h.p.x == 1);
}
"#);
    // Whether the argument is copied before or after a later one changes it
    // depends on the checks of the call, so neither value may be assumed.
    refused("copy_into_argument", "E0405", r#"
fn set(h: *H) -> int { h.p.x = 77; return 1; }
fn need(p: P, z: int) -> int
    ensures result == p.x
{ return p.x; }
fn main() {
    let h = new H { p: P { x: 1, y: 2 }, n: 0 };
    println([1, 2, 3][need(h.p, set(h))]);
}
"#);
    proves("copies_stay_apart", &format!("{POINT}{}", r#"
fn bump(p: P) -> int { p.x = p.x + 1; return p.x; }
fn main() {
    let v = P { x: 1, y: 2 };
    let w = v;
    w.x = 9;
    let h = new H { p: w, n: 3 };
    w.y = 4;
    h.p.y += 5;
    bump(v);
    prove(v.x == 1 && w.x == 9 && w.y == 4);
    prove(h.p.x == 9 && h.p.y == 7);
    println(v.x, w.x, h.p.y);
}
"#), "1 9 7\n");
}

#[test]
fn deferred_statements_change_the_state_they_leave() {
    refuses("defer_block", "E0400", r#"
fn main() {
    let i = 0;
    { defer i = 1000000; println(i); }
    prove(i == 0);
}
"#);
    refuses("defer_reads_late", "E0405", r#"
fn main() {
    let a = [1, 2, 3];
    let i = 0;
    defer println(a[i]);
    i = 1000000;
}
"#);
    refuses("defer_in_loop", "E0403", r#"
fn main() {
    let arr = [1, 2, 3];
    let i = 0;
    for n in 0..3
        invariant i >= 0 && i < 3
    { defer i = i + 1000000; println(n, arr[i]); }
}
"#);
    refuses("defer_before_continue", "E0403", r#"
fn main() {
    let i = 0;
    for n in 0..3
        invariant i == 0
    { defer i = 5; if n == 1 { i = 0; continue; } i = 0; }
}
"#);
    refuses("defer_after_break", "E0400", r#"
fn main() {
    let i = 0;
    while true { defer i = 5; break; }
    prove(i == 0);
}
"#);
    refuses("defer_and_ensures", "E0401", r#"
struct S { i: int; }
fn next(s: *S) -> int
    ensures s.i >= 0 && s.i < 3
{
    s.i = 0;
    defer s.i = 1000000;
    return 0;
}
fn main() { next(new S { i: 0 }); }
"#);
    // Latest first, and the result was evaluated before any of them.
    proves("defer_order", r#"
struct S { i: int; }
fn f(s: *S) -> int
    ensures result == 1 && s.i == 7
{
    s.i = 1;
    defer s.i = 7;
    defer { prove(s.i == 1); s.i = 3; }
    return s.i;
}
fn main() {
    let s = new S { i: 0 };
    let r = f(s);
    prove(s.i == 7);
    println(r, s.i);
}
"#, "1 7\n");
}

#[test]
fn a_store_finds_its_place_after_the_value_has_run() {
    let shared = r#"
struct E { x: int; d: int[]; }
struct D { a: int[]; own o: *E; log: int; }
fn say(d: *D, n: int) -> int { d.log = d.log * 10 + n; return n; }
fn same(d: *D, n: int) -> *D { say(d, n); return d; }
fn renew(d: *D, n: int) -> int { d.a = make int[n]; d.o = new E { x: 0, d: make int[n] }; return say(d, 3); }
"#;
    refuses("store_after_shrink", "E0405", &format!("{shared}{}", r#"
fn main() {
    let d = new D { a: make int[100], o: new E { x: 0, d: make int[1] }, log: 0 };
    d.a[99] = renew(d, 2);
}
"#));
    // The slice and the object of the store are replaced by the value, while
    // calls and the index keep their order.
    runs("store_order", &format!("{shared}{}", r#"
fn main() {
    let d = new D { a: make int[1], o: new E { x: 0, d: make int[1] }, log: 0 };
    same(d, 1).a[say(d, 2)] = renew(d, 5);
    println(d.log, d.a.len, d.a[2]);
    d.log = 4;
    d.a[d.log] = renew(d, 6);
    d.o.d[5] = renew(d, 7);
    d.o.x = renew(d, 8);
    println(d.a[4], d.o.d[5], d.o.x);
}
"#), "231 5 3\n0 0 3\n");
    // Rows of a grid are replaced as well, inline structs stay where they are.
    runs("store_rows", r#"
struct P { x: int; y: int; }
fn renew(g: int[][], n: int) -> int { g[1] = make int[n]; return n; }
fn bump(p: P[], n: int) -> int { p[1].x = 5; return n; }
fn main() {
    let g = make int[][2];
    g[1] = make int[1];
    g[1][6] = renew(g, 7);
    let p = [P { x: 0, y: 0 }, P { x: 0, y: 0 }];
    p[1].y = bump(p, 3);
    println(g[1].len, g[1][6], p[1].x, p[1].y);
}
"#, "7 7 5 3\n");
}

const NODE: &str = "struct N { x: int; next: *N; }\n";

#[test]
fn pointers_to_one_object_keep_no_stale_facts() {
    let refused = |name: &str, code: &str, body: &str| refuses(name, code, &format!("{NODE}{body}"));
    refused("alias_in_result", "E0405", r#"
fn mk(v: int, n: *N) -> *N { return new N { x: v, next: n }; }
fn main() {
    let arr = [1, 2, 3];
    let s = new N { x: 0, next: null };
    let a = mk(7, s);
    s.x = 1;
    let p = a.next;
    p.x = 1000000;
    println(arr[s.x]);
}
"#);
    refused("alias_after_walk", "E0405", r#"
fn main() {
    let table = [10, 20, 30];
    let head = new N { x: 0, next: null };
    let cur = head;
    while cur.next != null { cur = cur.next; }
    head.x = 1;
    cur.x = 1000000;
    println(table[head.x]);
}
"#);
    refused("alias_or_null", "E0400", r#"
fn f(a: *N, c: bool) {
    let p: *N = null;
    if c { p = a; }
    a.x = 1;
    if p != null { p.x = 1000000; }
    prove(a.x == 1);
}
fn main() { f(new N { x: 0, next: null }, true); }
"#);
    refused("alias_after_loop", "E0400", r#"
fn main() {
    let a = new N { x: 0, next: null };
    let p: *N = null;
    for i in 0..2 { p = a; }
    a.x = 1;
    if p != null { p.x = 1000000; }
    prove(a.x == 1);
}
"#);
    refused("alias_through_callee", "E0400", r#"
fn link(a: *N, b: *N) { a.next = b; }
fn main() {
    let a = new N { x: 0, next: null };
    let b = new N { x: 1, next: null };
    link(a, b);
    let p = a.next;
    if p != null { p.x = 5; }
    prove(b.x == 1);
}
"#);
    proves("separate_objects", &format!("{NODE}{}", r#"
fn set(n: *N, v: int) { n.x = v; }
fn main() {
    let a = new N { x: 0, next: null };
    let b = new N { x: 1, next: null };
    set(b, 8);
    for i in 0..3 { b.x = i; }
    prove(a.x == 0);
    b.next = a;
    b.x = 8;
    prove(b.next.x == 0);
    b.next.x = 4;
    prove(b.x == 8 && b.next.x == 4);
    println(b.next.x, b.x);
}
"#), "4 8\n");
}

#[test]
fn postconditions_speak_about_the_arguments_of_the_caller() {
    refuses("ensures_scalar", "E0401", r#"
fn clampy(i: int, n: int) -> int
    requires n > 0
    ensures result >= 0 && result < n
{
    if i < 0 { return 0; }
    n = 5000000;
    if i >= n { return n - 1; }
    return i;
}
fn main() { println([1, 2, 3][clampy(4000000, 3)]); }
"#);
    refuses("ensures_slice", "E0401", r#"
fn last(a: int[]) -> int
    requires a.len > 0
    ensures result >= 0 && result < a.len
{ a = make int[1000000]; return a.len - 1; }
fn main() { let a = [1, 2, 3]; println(a[last(a)]); }
"#);
    refuses("ensures_pointer", "E0401", r#"
struct S { i: int; }
fn fix(s: *S, t: *S)
    ensures s.i == 0
{ s = t; s.i = 0; }
fn main() { fix(new S { i: 1000000 }, new S { i: 1 }); }
"#);
    refuses("ensures_struct", "E0401", r#"
struct P { x: int; y: int; }
fn f(p: P) -> int
    ensures result == p.x
{ p.x = 1000; return 1000; }
fn main() { println(f(P { x: 1, y: 2 })); }
"#);
    // The runtime check compares with the entry value as well.
    traps("ensures_runtime", r#"
fn f(x: int) -> int
    ensures result * result > x * x
{ x = x - 100; return x + 1; }
fn main() { println(f(94)); println(f(5)); println(f(50)); }
"#, "");
    proves("ensures_entry", r#"
struct P { x: int; y: int; }
fn half(n: int) -> int
    requires n >= 0
    ensures result <= n
{ n = n / 2; return n; }
fn swap(p: P) -> P
    ensures result.x == p.y && result.y == p.x
{ let t = p.x; p.x = p.y; p.y = t; return p; }
fn main() {
    let q = swap(P { x: 3, y: 4 });
    prove(q.x == 4);
    println(half(9), q.x, q.y);
}
"#, "4 4 3\n");
}

#[test]
fn postconditions_of_void_functions_are_checked() {
    refuses("void_end", "E0401", r#"
struct S { i: int; }
impl S { fn reset(self) ensures self.i == 0 { self.i = 1000000; } }
fn main() { let s = new S { i: 2 }; s.reset(); println([1, 2, 3][s.i]); }
"#);
    refuses("void_one_path", "E0401", r#"
struct S { x: int; }
fn f(s: *S, c: bool)
    ensures s.x == 1
{ if c { s.x = 1; return; } s.x = 5; }
fn main() { f(new S { x: 0 }, false); }
"#);
    traps("void_runtime", r#"
struct S { x: int; }
fn f(s: *S)
    ensures s.x * s.x < 10
{ println(s.x); s.x = s.x * s.x; }
fn main() { let s = new S { x: 2 }; f(s); }
"#, "2\n");
}

#[test]
fn unknown_pointers_and_casts_forget_what_they_may_write() {
    refuses("opaque_argument", "E0405", r#"
struct S { x: int; }
fn poke(s: *S) { s.x = 1000000; }
fn main() {
    let s = new S { x: 1 };
    let v = [s];
    s.x = 2;
    poke(v[0]);
    println([1, 2, 3][s.x]);
}
"#);
    refuses("nested_argument", "E0400", r#"
struct S { x: int; }
struct W { s: *S; }
fn stash(w: *W, s: *S) { w.s = s; }
fn poke(w: *W) { for i in 0..1 { w.s.x = 1000000; } }
fn main() {
    let s = new S { x: 1 };
    let w = new W { s: new S { x: 1 } };
    stash(w, s);
    s.x = 1;
    poke(w);
    prove(s.x == 1);
}
"#);
    refuses("cast_store", "E0400", r#"
struct S { x: int; }
fn main() {
    let s = new S { x: 1 };
    let p = s as *int;
    p[0] = 7;
    prove(s.x == 1);
}
"#);
    refuses("cast_argument", "E0405", r#"
struct S { x: int; }
fn w(p: *int) { p[0] = 1000000; }
fn main() {
    let s = new S { x: 1 };
    w(s as *int);
    println([1, 2][s.x]);
}
"#);
}

#[test]
fn continue_keeps_the_checks_of_the_loop() {
    traps("continue_step", r#"
fn sq(x: int) -> int { return x * x; }
fn main() {
    let a = [1, 1, 1];
    let j = 0;
    let n = 0;
    for (let i = 0; i < 3; i = i + 1 + a[j] * 0) {
        n = n + 1;
        j = 0;
        if n == 2 { j = sq(5000000) * 8; if j > 5 { continue; } }
        j = 0;
        println(i);
    }
}
"#, "0\n");
    traps("continue_invariant", r#"
fn main() {
    let i = 0;
    for (let n = 0; n < 6; n += 1)
        invariant i * i < 9
    {
        println(i);
        if n == 2 { i = 700; continue; }
        i = 1;
    }
}
"#, "0\n1\n1\n");
}

#[test]
fn the_length_of_a_string_is_a_stable_fact() {
    proves("text_length", r#"
fn count(s: str) -> int {
    let bytes = s as *u8;
    let n = 0;
    let i = 0;
    while i < s.len
        invariant i >= 0 && n >= 0 && n <= i
    {
        prove(i < s.len);
        if (bytes[i] as int) == 97 { n = n + 1; }
        i = i + 1;
    }
    return n;
}
fn main() {
    let s = "banana";
    prove(s.len == s.len && s.len >= 0);
    prove("abc".len == 3);
    let t = f"{s}{s}";
    prove(t.len == 12);
    let room = new u8[s.len + 1];
    if room != null { room[s.len] = 0 as u8; }
    println(count(s), t.len);
    free(room);
}
"#, "3 12\n");
    // Writing bytes can move the end of the text.
    refuses("text_overwritten", "E0400", r#"
fn cut(p: *u8) { p[0] = 0 as u8; }
fn main() {
    let s = f"{12}{34}";
    let n = s.len;
    cut(s as *u8);
    prove(s.len == n);
}
"#);
    refuses("text_reassigned", "E0400", r#"
fn main() {
    let s = "abc";
    let n = s.len;
    s = "abcd";
    prove(s.len == n);
}
"#);
}

#[test]
fn raw_accesses_are_proven_or_counted() {
    let unchecked = |source: &str| {
        let report = verify(source, VerifyMode::Strict).unwrap_or_else(|e| panic!("{e}"));
        (report.raw_accesses.len(), report.to_json(), report.format_text("main.qed"))
    };
    let (count, json, text) = unchecked(r#"
fn main() {
    let n = 5;
    let p = new int[n];
    for i in 0..n { p[i] = i; }
    let bytes = p as *u8;
    bytes[39] = 1 as u8;
    println(p[0], p[n - 1]);
}
"#);
    assert_eq!(count, 0, "{text}");
    assert!(json.contains("\"unchecked_raw_accesses\":0"), "{json}");
    assert!(text.ends_with("0 disproven — Q.E.D.\n"), "{text}");

    // Nothing here says how large the allocations are. An update reads and
    // writes.
    let (count, json, text) = unchecked(r#"
struct S { p: *int; }
fn get(p: *int, i: int) -> int { return p[i]; }
fn add(s: *S) { s.p[1] += 1; }
fn last(names: *str, n: int) -> str { return names[n]; }
fn main() { println("ok"); }
"#);
    assert_eq!(count, 4, "{text}");
    assert!(json.contains("\"unchecked_raw_accesses\":4"), "{json}");
    assert!(text.ends_with("0 disproven, 4 unchecked raw accesses — Q.E.D.\n"), "{text}");
}

#[test]
fn definite_violations_of_an_allocation_are_errors() {
    for (name, body) in [
        ("raw_end", "let p = new int[4]; p[4] = 1;"),
        ("raw_negative", "let p = new int[4]; println(p[-1]);"),
        ("raw_loop", "let p = new int[4]; for i in 0..3 { p[i + 4] = i; }"),
        ("raw_bytes", "let p = new u8[8]; let q = p as *int; q[1] = 5;"),
        ("raw_slice", "let a = make int[3]; let p = a.ptr; println(p[3]);"),
        ("raw_smaller", "let p = new int[9]; if p != null { p = new int[2]; } p[2] = 1;"),
    ] {
        let source = format!("fn main() {{ {body} }}");
        refuses(name, "E0405", &source);
        let error = verify(&source, VerifyMode::Hybrid).expect_err(name);
        assert_eq!(error.code, "E0405", "{name}: {error}");
    }
}

#[test]
fn a_range_loop_keeps_its_counter_in_range() {
    // The bounds of the range can be anything, even an overflowed product.
    proves("range_forms", r#"
fn count(w: int, a: int[]) -> int {
    let n = 0;
    for i in 0..w - 1 { if i == 3 { continue; } n += 1; }
    for i in 1..w * 2 { n += 1; }
    for i in 0..w / 2 { for j in i..w - 1 { n += 1; } }
    for i in 0..a.len / 2 { n += a[i]; }
    return n;
}
fn main() { println(count(6, [1, 2, 3, 4])); }
"#, "30\n");
    // A body that assigns the counter gives up the guarantee.
    refuses("range_assigned", "E0403", r#"
fn main() { let s = 0; for i in 0..10 { s += i; i = i + 100; } println(s); }
"#);
    refuses("range_assigned_in_defer", "E0403", r#"
fn main() { for i in 0..10 { defer i = i + 100; if i == 2 { continue; } } }
"#);
}

#[test]
fn an_exhaustive_match_never_takes_an_arm_of_another_variant() {
    let op = r#"
enum Op { Add = 1, Sub, Mul = 9 }
fn name(o: Op) -> str {
    match o { Op.Add => { return "add"; } Op.Sub => { return "sub"; } Op.Mul => { return "mul"; } }
}
"#;
    let source = |rest: &str| format!("{op}{rest}");
    // A number that is certainly wrong is an error in both modes.
    let constant = source("fn main() { println(name(77 as Op)); }");
    refuses("enum_constant", "E0314", &constant);
    assert_eq!(verify(&constant, VerifyMode::Hybrid).expect_err("77").code, "E0314");

    // Other sources of numbers that are not variants: a cast that is not
    // proven, zeroed storage, C code, a pointer with another type.
    for (name, code, rest) in [
        ("enum_cast", "E0314", "fn main(argc: int, argv: *str) -> int { println(name((argc + 6) as Op)); return 0; }"),
        ("enum_zeroed", "E0319", "fn main() { let a = make Op[2]; println(name(a[0])); }"),
        ("enum_from_c", "E0319", "extern fn abs(n: i32) -> Op;\nfn main() { println(name(abs(-5))); }"),
        ("enum_punned", "E0319", r#"
struct S { o: Op; }
fn main() { let s = new S { o: Op.Add }; let p = s as *int; p[0] = 4; println(name(s.o)); }
"#),
    ] {
        refuses(name, code, &source(rest));
        traps(name, &source(rest), "");
    }

    let checked = source(r#"
struct S { o: Op; }
fn parse(n: int) -> str {
    if n == 1 || n == 2 || n == 9 { return name(n as Op); }
    return "?";
}
fn main() {
    let s = new S { o: 2 as Op };
    let all = [Op.Mul, s.o];
    for o in all { println(name(o)); }
    println(parse(9), parse(3));
}
"#);
    proves("enum_proven", &checked, "mul\nsub\nmul ?\n");
    let report = verify(&checked, VerifyMode::Strict).unwrap();
    assert!(report.obligations.iter().any(|o| o.kind == "enum cast"), "{}", report.format_text("main.qed"));
}

#[test]
fn strict_programs_can_import_the_standard_library() {
    let mut modules: Vec<String> = fs::read_dir("std")
        .unwrap()
        .filter_map(|entry| entry.unwrap().file_name().into_string().ok())
        .filter_map(|name| name.strip_suffix(".qed").map(str::to_string))
        .collect();
    modules.sort_unstable();
    assert!(modules.len() >= 17, "{modules:?}");
    for module in modules {
        let source = format!("import std.{module};\nfn main() {{ println(1); }}\n");
        let report = verify(&source, VerifyMode::Strict).unwrap_or_else(|e| panic!("std.{module}: {e}"));
        assert_eq!(report.runtime_count(), 0, "std.{module}");
    }
}

#[test]
fn a_later_argument_leaves_an_earlier_struct_unknown() {
    let shared = r#"
struct P { x: int; y: int; }
struct H { p: P; n: int; }
fn set(h: *H) -> int { h.p.x = 77; return 1; }
fn first(p: P, z: int) -> int ensures result == p.x { return p.x; }
fn second(p: P, z: int) -> int ensures result == p.y { return p.y; }
"#;
    for value in [1, 77] {
        refuses("changed_argument", "E0400", &format!("{shared}
fn main() {{
    let h = new H {{ p: P {{ x: 1, y: 2 }}, n: 0 }};
    let r = first(h.p, set(h));
    prove(r == {value});
}}
"));
    }
    proves("unchanged_part", &format!("{shared}{}", r#"
fn main() {
    let h = new H { p: P { x: 1, y: 2 }, n: 0 };
    let r = second(h.p, set(h));
    prove(r == 2);
    println(r);
}
"#), "2\n");
}

#[test]
fn inlining_keeps_a_place_in_memory() {
    // The inliner saved an inline struct as a copy when a later part of the
    // statement was inlined: the store went into the copy.
    runs("inline_place", r#"
struct P { x: int; y: int; }
impl P { fn add(self, n: int) -> int { self.y += n; return self.y; } }
struct H { p: P; n: int; }
enum E { A, B(int) }
struct K { e: E; n: int; }
fn put(p: P[], n: int) -> int { p[1].x = 5; return n; }
fn set(h: *H) -> int { h.p.x = 77; return 1; }
fn first(p: P, z: int) -> int { return p.x; }
fn swap(k: *K) -> int { k.e = E.B(5); return 2; }
fn show(e: E, n: int) -> int { match e { E.A => { return 0; } E.B(v) => { return v; } } }
fn main() {
    let a = [P { x: 0, y: 0 }, P { x: 0, y: 0 }];
    a[1].y = put(a, 3);
    println(a[1].x, a[1].y);
    a[1].add(put(a, 4));
    let h = new H { p: P { x: 1, y: 2 }, n: 0 };
    h.p.add(set(h));
    println(a[1].y, h.p.y);
    h.p.x = 1;
    println(first(h.p, set(h)));
    let k = new K { e: E.A, n: 0 };
    println(show(k.e, swap(k)));
}
"#, "5 3\n7 3\n1\n0\n");
}

/// The program does not evaluate a condition that is proven, so what stopping
/// in it would mean for the code after it must not be kept.
#[test]
fn a_proven_condition_tells_nothing_about_its_evaluation() {
    refuses("prove_never_returns", "E0400", r#"
fn absurd() -> int ensures false { while true {} }
fn main() { let x = 1; prove(absurd() == 7); prove(x == 2); println(x); }
"#);
    refuses("prove_divides", "E0404", r#"
fn f(x: int) { prove(10 / x == 10 / x); prove(x != 0); println(x); }
fn main() { f(0); }
"#);
    traps("prove_divides_later", r#"
fn f(x: int) { prove(10 / x == 10 / x); println("f"); prove(x != 0); println(x); }
fn main() { f(0); }
"#, "f\n");
}
