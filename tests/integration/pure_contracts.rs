//! `requires`, `ensures`, `invariant` and `prove` may not change anything
//! (`E0411`): one that is proven does not run, and neither the prover nor the
//! memory check follows what it would change.
use super::backend_audit::check_all;
use super::prover_audit::verify;
use super::*;

/// Verification refuses the source with this message.
fn refused(name: &str, source: &str, parts: &[&str]) {
    let error = verify(source, VerifyMode::Hybrid).err().unwrap_or_else(|| panic!("{name}: accepted"));
    assert_eq!(error.code, "E0411", "{name}: {error}");
    let text = error.to_string();
    for part in parts {
        assert!(text.contains(part), "{name}: '{part}' is missing in {text}");
    }
}

const BOX: &str = "struct B { own xs: int[]; own s: str; x: int; }
let g = 0;
fn tick() -> bool { g += 1; return true; }
fn cut(b: *B, n: int) -> bool requires n > 0 { b.xs = [1]; return true; }
fn put(b: *B, n: int) -> bool { b.s = f\"new{n}\"; return n > 0; }
fn one() -> int { return [1][0]; }
impl B { fn up(self: *B) -> bool { self.x += 1; return true; } }
fn made() -> *B { return new B { xs: [one(), 2, 3], s: f\"old{one()}\", x: 0 }; }
";

/// Each of these read past the end of an array, printed freed memory or proved
/// something false.
#[test]
fn what_the_prover_and_the_memory_check_missed_is_refused() {
    let cases = [
        ("two levels", "fn h(b: *B, n: int) -> bool requires cut(b, n) { return true; }
fn f(b: *B, n: int) -> int requires h(b, n) { return n; }
fn main() { let b = made(); if b.xs.len == 3 { let k = f(b, one()); println(b.xs[2], k); } }", "'cut' changes the field 'B.xs' at main.qed:4"),
        ("false proof", "fn h(b: *B) -> bool requires b.up() { return true; }
fn f(b: *B) requires h(b) { }
fn main() { let b = made(); f(b); prove(b.x == 0); println(b.x); }", "changes the field 'B.x' at main.qed:7"),
        ("freed by requires", "fn f(b: *B) requires put(b, one()) { }
fn main() { let b = made(); let q = b.s; f(b); println(q); }", "the 'requires' in 'f' has a side effect: 'put'"),
        ("freed by ensures", "fn f(b: *B) -> str ensures put(b, 1) { return b.s; }
fn main() { println(f(made())); }", "the 'ensures' in 'f'"),
        ("freed by invariant", "fn main() { let b = made(); let q = b.s; let i = 0; while i < 1 invariant put(b, 1) { i += 1; } println(q); }", "the 'invariant' in 'main'"),
        ("freed for an argument", "fn f(b: *B, q: str) requires put(b, 1) { println(q); }
fn main() { let b = made(); f(b, b.s); }", "the 'requires' in 'f'"),
        ("skipped proof", "fn main() { prove(tick() || true); println(g); prove(g == 0); }", "the 'prove' in 'main' has a side effect: 'tick' changes the module variable 'g' at main.qed:3"),
        ("four levels", "fn a() -> bool requires tick() { return true; }
fn b() -> bool requires a() { return true; }
fn c() -> bool ensures b() { return true; }
fn d() requires c() { }
fn main() { d(); }", "'tick' changes the module variable 'g'"),
        ("through calls", "fn a() -> bool { return tick(); }
fn b() -> bool { return a(); }
fn main() { prove(b()); }", "called through 'b' and 'a'"),
        ("unused", "fn f() requires tick() { }
fn main() { }", "the 'requires' in 'f'"),
        ("in a loop", "fn main() { for i in 0..2 invariant tick() { println(i); } }", "the 'invariant' in 'main'"),
        ("in a test", "fn main() { }
test \"t\" { prove(tick()); }", "the 'prove' in 't'"),
        ("extern", "extern \"abs\" fn c_abs(n: i32) -> i32 requires tick();
fn main() { println(c_abs(1)); }", "the 'requires' in 'c_abs'"),
        ("method", "impl B { fn f(self: *B) -> int requires self.up() { return 1; } }
fn main() { println(made().f()); }", "'B.up' changes the field 'B.x'"),
        ("default argument", "fn f(n: fn() -> bool = tick) -> bool { return n(); }
fn main() { prove(f()); }", "'tick' changes the module variable 'g'"),
        ("interface contract", "interface Act { fn act(self) -> bool; }
impl Act for B { fn act(self) -> bool { return tick(); } }
fn f(a: Act) requires a.act() { }
fn main() { f(made()); }", "'tick' changes the module variable 'g'"),
        ("generic contract", "fn set<T>(xs: T[], v: T) -> bool requires xs.len > 0 { xs[0] = v; return true; }
fn f<T>(xs: T[], v: T) requires set(xs, v) { }
fn main() { f([one()], 2); }", "the 'requires' in 'f"),
    ];
    for (name, source, part) in cases {
        refused(name, &format!("{BOX}{source}\n"), &[part, "hint: "]);
    }
}

const WORLD: &str = r#"import std/vec;
import std/map;
import std/str;
import std/fs;
import std/os;
import std/thread;
import std/random;
let g = 0;
let gv: *Vec<int> = new_vec();
struct P { x: int; }
struct B { own s: str; own xs: int[]; p: *P; }
struct V { n: int; p: *P; }
interface Act { fn act(self) -> bool; }
struct Bad { p: *P; }
impl Act for Bad { fn act(self) -> bool { self.p.x += 1; return true; } }
struct Good { k: int; }
impl Act for Good { fn act(self) -> bool { return self.k > 0; } }
enum E { Q(*P), N }
fn tick() -> bool { g += 1; return true; }
fn one() -> int { return [1][0]; }
impl P { fn inc(self: *P) -> bool { self.x += 1; return true; } fn equals(self, o: P) -> bool { println("eq"); return self.x == o.x; } }
fn w(p: *P) -> bool { p.x += 1; return true; }
fn gen<T>(xs: T[], v: T) -> bool { xs[0] = v; return true; }
fn eat(own xs: int[]) -> bool { return xs.len >= 0; }
fn eatp(own p: *P) -> bool { return p.x >= 0; }
fn eato(own o: Option<int[]>) -> bool { return true; }
extern "abs" fn c_abs(n: i32) -> i32;
fn getp(b: *B) -> *P { return b.p; }
fn run(f: closure() -> bool) -> bool { return f(); }
fn runf(f: fn(*P) -> bool, p: *P) -> bool { return f(p); }
"#;

/// Every way to change, free, give away or show something that was there before.
#[test]
fn every_kind_of_effect_is_refused() {
    let cases = [
        ("var", r#""#, r#"tick()"#),
        ("method", r#""#, r#"b.p.inc()"#),
        ("slice", r#""#, r#"gen(b.xs, 7)"#),
        ("map", r#""#, r#"m.insert(1, 2)"#),
        ("gvec", r#"fn h() -> bool { gv.push(1); return true; }"#, r#"h()"#),
        ("free", r#"fn h(b: *P) -> bool { free(b); return true; }"#, r#"h(p)"#),
        ("eat", r#""#, r#"eat(b.xs)"#),
        ("eato", r#""#, r#"eato(Option.Some(b.xs))"#),
        ("take", r#"fn h(b: *B) -> bool { let s = move b.s; return s.len > 0; }"#, r#"h(b)"#),
        ("print", r#"fn h() -> bool { println("x"); return true; }"#, r#"h()"#),
        ("c", r#"fn h() -> bool { return c_abs(1) > 0; }"#, r#"h()"#),
        ("closure", r#""#, r#"run(fn() -> bool { p.x += 1; return true; })"#),
        ("closurevar", r#"let k = 0;"#, r#"run(fn() -> bool { g += 1; return true; })"#),
        ("fnval", r#""#, r#"runf(w, p)"#),
        ("iface", r#"fn h(a: Act) -> bool { return a.act(); }"#, r#"h(new Bad { p: p })"#),
        ("bound", r#"fn h<T: Act>(a: T) -> bool { return a.act(); }"#, r#"h(new Bad { p: p })"#),
        ("copyval2", r#"fn h(v: V) -> bool { let c = new V { n: v.n, p: v.p }; let q = c.p; q.x = 9; return true; }"#, r#"h(val)"#),
        ("arr", r#"fn h(p: *P) -> bool { let a = [p, new P { x: 1 }]; a[1].x = 2; return true; }"#, r#"h(p)"#),
        ("raw", r#"fn h(p: *P) -> bool { let q = p as ptr as *int; q[0] = 5; return true; }"#, r#"h(p)"#),
        ("enum", r#"fn h(e: E) -> bool { match e { E.Q(p) => { p.x = 3; } E.N => { } } return true; }"#, r#"h(E.Q(p))"#),
        ("getp", r#"fn h(b: *B) -> bool { let q = getp(b); q.x = 3; return true; }"#, r#"h(b)"#),
        ("rec", r#"fn h(p: *P, n: int) -> bool { if n == 0 { return p.inc(); } return h(p, n - 1); }"#, r#"h(p, one())"#),
        ("fs", r#"fn h() -> bool { fs.write_file("/tmp/qf/contracts/evil/zz", "x"); return true; }"#, r#"h()"#),
        ("random", r#"fn h() -> bool { return random.range(0, 5) >= 0; }"#, r#"h()"#),
        ("mutex", r#"fn h(m: *thread.Mutex<int>) -> bool { let l = m.lock(); return true; }"#, r#"h(thread.new_mutex(1))"#),
        ("assertin", r#"fn h() -> bool { assert(tick()); return true; }"#, r#"h()"#),
        ("defer", r#"fn h() -> bool { defer tick(); return true; }"#, r#"h()"#),
        ("loop", r#"fn h() -> bool { while tick() { break; } return true; }"#, r#"h()"#),
        ("eq", r#""#, r#"P { x: 1 } == P { x: one() }"#),
        ("cond", r#""#, r#"one() == 1 && tick()"#),
        ("fldfn", r#"struct F { f: fn(*P) -> bool; } fn h(f: *F, p: *P) -> bool { return f.f(p); }"#, r#"h(new F { f: w }, p)"#),
        ("gather", r#"fn h(v: *Vec<*P>) -> bool { for q in v { q.x += 1; } return true; } fn mk(p: *P) -> bool { let v: *Vec<*P> = new_vec(); return h(v); } fn z(b: *B) -> bool { let a = [b.p]; for q in a { q.x += 1; } return true; }"#, r#"z(b)"#),
        ("tuple", r#"fn h(p: *P) -> bool { let t = (p, 1); let (q, n) = t; q.x += n; return true; }"#, r#"h(p)"#),
        ("opt", r#"fn h(p: *P) -> bool { let o: Option<*P> = Option.Some(p); if let Option.Some(q) = o { q.x = 5; } return true; }"#, r#"h(p)"#),
        ("copyfrom", r#"fn h(p: *P) -> bool { let a = new *P[2]; a[0] = p; let c = a; c[0].x = 3; return true; }"#, r#"h(p)"#),
        ("exit", r#"fn h() -> bool { os.exit(3); return true; }"#, r#"h()"#),
        ("atomic", r#"fn h(a: *thread.AtomicInt) -> bool { return a.add(1) >= 0; }"#, r#"h(thread.new_atomic(1))"#),
    ];
    for (name, items, cond) in cases {
        let source = format!(
            "{WORLD}{items}
fn main() {{
    let b = new B {{ s: f\"s{{one()}}\", xs: [one(), 2], p: new P {{ x: one() }} }};
    let p = new P {{ x: one() }}; let v: *Vec<int> = new_vec(); v.push(one());
    let m: *Map<int, int> = new_map(); let val = V {{ n: 1, p: p }};
    prove({cond});
}}\n"
        );
        refused(name, &source, &[]);
    }
}

/// What a contract makes for itself it may change, and `std` works in it.
#[test]
fn contracts_may_work_with_what_they_create() {
    let source = r#"import std/vec;
import std/map;
import std/str;
import std/math;
import std/strbuf;
import std/sort;
import std/os;
import std/json;
import std/fmt;
interface Shape { fn area(self) -> int; }
struct Sq { k: int; name: str; }
impl Shape for Sq { fn area(self) -> int { return self.k * self.k; } }
struct Node { v: int; own next: *Node; }
enum E { A(int), B(str), C }
struct P { x: int; y: int; }
impl P { fn moved(self, by: int) -> P { let c = P { x: self.x, y: self.y }; c.x += by; return c; } fn bump(self: *P) -> int { self.x += 1; return self.x; } }
fn label(name: str, n: int) -> str { let parts = [name, f"{n}"]; let t = parts.join("-"); return t + "!"; }
fn listed(v: *Vec<int>) -> int { let c = v.clone(); c.push(4); sort.sort_vec(c); let s = 0; for x in c { s += x; } return s; }
fn words(s: str) -> int { let v: *Vec<str> = new_vec(); v.push(s); v.push("b"); v.push(f"{s}"); let m: *Map<str, int> = new_map(); m.insert(s, 3); m.insert("q", v.len); return m.get("q").unwrap_or(0) + s.split(" ").len; }
fn chain(n: int) -> int { let head: *Node = null; for i in 0..n { let k = new Node { v: i, next: move head }; head = move k; } let s = 0; let at = head; while at != null { s += at.v; at = at.next; } return s; }
fn twice(f: closure(int) -> int, n: int) -> int { return f(f(n)); }
fn tw(f: fn(int) -> int, n: int) -> int { return f(f(n)); }
fn inc(n: int) -> int { return n + 1; }
fn fib(n: int) -> int { if n < 2 { return n; } return fib(n - 1) + fib(n - 2); }
fn sum<T: Shape>(a: T, b: Shape) -> int { return a.area() + b.area(); }
fn kind(e: E) -> int { match e { E.A(n) => { return n; } E.B(s) => { return s.len; } E.C => { return 0; } } }
fn local(p: *P) -> int { let c = P { x: p.x, y: p.y }; let q = new P { x: p.x, y: 0 }; q.x += 2; c.bump(); return c.x + q.x + q.bump(); }
fn build(s: str) -> str { let b = new_strbuf(); b.append(s); b.append(",x"); return b.to_str(); }
fn cnt(xs: int[]) -> int { let b = make bool[xs.len + 1]; let n = 0; for i, x in xs { b[i] = x > 1; if b[i] { n += 1; } } return n; }
fn all(p: *P, v: *Vec<int>, s: str, xs: int[], e: E, sh: Shape, n: int) -> int
  requires label(s, n).len > 2
  requires listed(v) > 0
  requires words(s) > 0
  requires chain(n + 3) > 0
  requires tw(inc, n) > n
  requires fib(n + 3) > 1
  requires sum(new Sq { k: 2, name: s }, sh) > 0
  requires kind(e) >= 0
  requires local(p) > 0
  requires build(s).len > 0
  requires cnt(xs) >= 0
  requires s.upper().starts_with("A") && s.contains("b") && s.replace("a", "bb").len > 0
  requires p.moved(3).x > 3
  requires math.sqrt(4.0) == 2.0 && v.get(0) >= 0
  requires json.parse("[1, 2]").ok()
  requires xs.clone().len == xs.len
  ensures result >= 0 { return n; }
fn main() {
  let n = os.args().len; let v = new_vec<int>(); v.push(1); let k = 5;
  let p = new P { x: 1, y: 2 };
  prove(twice(fn(a: int) -> int { return a + k; }, n) > n || n >= 0);
  println(all(p, v, "abc", [1, 2, 3], E.B("x"), new Sq { k: 1, name: "s" }, n), p.x);
}
"#;
    check_all("pure_contracts", source, "0 1\n");
}

/// An `assert` always runs, so what it does is part of the program.
#[test]
fn an_assert_may_have_effects() {
    let source = format!("{BOX}
fn next(b: *B) -> int {{ b.x += 1; return b.x; }}
fn main() {{
    let b = made();
    assert(next(b) == 1, \"first\");
    assert(tick());
    assert(put(b, 7));
    prove(one() == 1 || b.x >= 0 || true);
    println(b.x, g, b.s);
}}\n");
    check_all("assert_effects", &source, "1 1 new7\n");
}

/// `h.data[i] = x` is a call into the module of inline arrays.
#[test]
fn a_contract_does_not_write_into_an_inline_array() {
    let types = "extern struct Row { v: int[2]; }\nextern struct H { data: u8[4]; rows: Row[2]; }\n";
    let main = "fn main() { let h = new H { data: [0; 4], rows: [Row { v: [1, 2] }; 2] }; prove(put(h)); println(h.data[0]); }";
    for (name, body) in [
        ("element", "h.data[0] = 9;"),
        ("nested", "h.rows[1].v[0] = 9;"),
        ("whole", "h.data = [9; 4];"),
        ("pointer", "let p = h.data.ptr; p[1] = 9;"),
    ] {
        refused(name, &format!("{types}fn put(h: *H) -> bool {{ {body} return true; }}\n{main}"), &["the 'prove' in 'main'", "'put'"]);
    }
    // A copy belongs to the contract.
    check_all("pure_inline_array", "extern struct H { data: int[4]; }
fn sum(h: *H) -> int {
    let c = h.data; c[0] += 1;
    let s = h.data[..]; s[1] = 5;
    let t = 0; for x in h.data { t += x; }
    return c[0] + s[1] + t;
}
fn first(h: *H) -> int requires sum(h) == 16 { return h.data[0]; }
fn main() { let h = new H { data: [1, 2, 3, 3] }; println(first(h), h.data[1]); }", "1 2\n");
}

#[test]
fn a_contract_may_panic_but_not_print_to_stderr() {
    refused("eprintln", "fn say() -> bool { eprintln(1); return true; }\nfn main() { prove(say()); }", &["'say' prints"]);
    check_all("pure_panic", "fn small(x: int) -> bool { if x > 5 { panic(\"big\"); } return true; }
fn f(x: int) -> int requires small(x) { return x; }
fn main() { println(f(3)); }", "3\n");
}
