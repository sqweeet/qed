//! Closures: function values that use the variables around them.

use super::backend_audit;
use super::memory_audit::runs;

#[path = "closures/captured.rs"]
mod captured;
#[path = "closures/inner.rs"]
mod inner;
#[path = "closures/rules.rs"]
mod rules;
#[path = "closures/operands.rs"]
mod operands;
#[path = "closures/together.rs"]
mod together;

/// The same output on every backend, and all memory is freed exactly once.
fn good(name: &str, source: &str, expected: &str) {
    backend_audit::check_all(name, source, expected);
    runs(name, source, expected);
}

#[test]
fn closures_capture_values_and_change_variables() {
    good("closures_basics", r##"
fn apply(f: closure(int) -> int, x: int) -> int { return f(x) + f(x); }
fn twice(x: int) -> int { return 2 * x; }
fn adder(n: int) -> closure(int) -> int { return fn(x: int) -> int => x + n; }
fn counter() -> closure() -> int { let n = 0; return move fn() -> int { n += 1; return n; }; }
struct Btn { cb: closure(int) -> int; }
fn main() {
  let k = 3;
  let f = fn(x: int) -> int => x + k;
  println(f(1), apply(f, 2), apply(twice, 5), apply(fn(x: int) -> int => x, 5));
  let total = 0;
  let inc = fn(x: int) { total += x; };
  for i in 0..5 { inc(i); }
  total += 100;
  inc(1);
  println(total);
  let a = adder(10); println(a(1));
  let c = counter(); c(); c(); println(c());
  let b = Btn { cb: adder(3) }; println(b.cb(4)); b.cb = adder(5); println(b.cb(4));
  let v: *Vec<closure(int) -> int> = new_vec();
  for i in 0..3 { v.push(fn(x: int) -> int => x * i); }
  v.push(twice);
  for g in v { println(g(7)); }
  let fact = fn(n: int) -> int { if n < 2 { return 1; } return n * fact(n - 1); };
  println(fact(5));
  let fk = fn(n: int) -> int { if n < 2 { return k; } return n * fk(n - 1); };
  println(fk(5));
}
"##, r##"4 10 20 10
111
11
3
7
9
0
7
14
14
120
360
"##);
}

#[test]
fn structs_enums_and_owners_are_captured() {
    good("closures_values", r##"
struct P { x: int; own name: str; }
struct S { a: int; b: int; }
enum Sh { Circle(int), Named(str), Nil }
enum Op { A(int), B }
fn owned() -> closure() -> int { let s = f"hello {1}"; return move fn() -> int => s.len; }
fn borrowed() { let s = f"hey {2}"; let f = fn() => println(s); f(); f(); println(s); }
fn structs() {
  let s = S { a: 1, b: 2 };
  let g = fn() -> int => s.a + s.b;
  println(g());
  let m = S { a: 1, b: 2 };
  let h = fn() { m.a += 10; };
  h(); h(); println(m.a, m.b);
  let p = P { x: 1, name: f"n{4}" };
  let q = fn() -> int => p.x + p.name.len;
  println(q());
}
fn enums() {
  let o = Op.A(4);
  let f = fn() -> int { match o { Op.A(n) => { return n; } Op.B => { return 0; } } };
  println(f());
  let e = Sh.Named(f"abc{1}");
  let g = fn() -> int { match e { Sh.Circle(n) => { return n; } Sh.Named(s) => { return s.len; } Sh.Nil => { return 0; } } };
  println(g(), g());
}
fn slices(xs: int[]) -> int { let f = fn(i: int) -> int => xs[i]; let t = 0; for i in 0..xs.len { t += f(i); } return t; }
fn main() {
  let f = owned(); println(f(), f());
  borrowed(); structs(); enums();
  let xs = make int[4]; xs[1] = 5; xs[3] = 6; println(slices(xs));
  let c = fn() => println("bye"); 
  { defer c(); println("in"); }
  let n = 0;
  let outer = fn() { let inner = fn() { n += 1; }; inner(); inner(); };
  outer(); println(n);
  f = owned(); println(f());
  let o: Option<closure(int) -> int> = None;
  o = Some(fn(x: int) -> int => x + n);
  match o { Some(g) => { println(g(4)); } None => {} }
}
"##, r##"7 7
hey 2
hey 2
hey 2
3
21 2
3
4
4 4
11
in
bye
2
7
6
"##);
}

#[test]
fn generic_functions_take_and_return_closures() {
    good("closures_generic", r##"
fn map2<T, U>(xs: T[], f: closure(T) -> U) -> *Vec<U> { let out: *Vec<U> = new_vec(); for x in xs { out.push(f(x)); } return out; }
fn compose<A, B, C>(f: closure(A) -> B, g: closure(B) -> C) -> closure(A) -> C { return move fn(x: A) -> C => g(f(x)); }
fn sq(x: int) -> int { return x * x; }
fn run(n: int, f: closure() -> void) { for i in 0..n { f(); } }
fn main() {
  let xs = [1, 2, 3];
  let k = 10;
  let a = map2(xs, fn(x: int) -> int => x * k);
  for v in a { println(v); }
  let b = map2(xs, sq); println(b.get(2));
  let c = map2(xs, fn(x: int) -> bool => x > 1); println(c.get(2));
  let h = compose(fn(x: int) -> int => x + k, sq); println(h(1));
  let l: closure(int) -> int = fn(x: int) -> int => x + k;
  println(l(1));
  let m: *Map<int, closure(int) -> int> = new_map();
  m.insert(1, fn(x: int) -> int => x + k);
  m.insert(1, fn(x: int) -> int => x - k);
  match m.get(1) { Some(g) => { println(g(3)); } None => {} } println(m[1](5));
}
"##, r##"10
20
30
9
true
121
11
-7
-5
"##);
}

#[test]
fn closures_keep_state_across_calls_defer_and_early_return() {
    good("closures_state", r##"
struct Acc { total: int; own log: *Vec<str>; }
struct V2 { x: int; y: int; }
enum Tree { Leaf(int), Node(*Pair) }
struct Pair { own l: Tree; own r: Tree; }
fn each2(n: int, f: closure(int) -> bool) -> int { for i in 0..n { if !f(i) { return i; } } return n; }
fn find_first(xs: int[], want: int) -> int {
  let at = -1;
  each2(xs.len, fn(i: int) -> bool { if i < xs.len && xs[i] == want { at = i; return false; } return true; });
  return at;
}
fn make_acc() -> closure(int) -> int {
  let a = new Acc { total: 0, log: new_vec() };
  return move fn(x: int) -> int { a.total += x; a.log.push(f"+{x}"); if x < 0 { return -1; } return a.total; };
}
fn state() -> closure() -> V2 { let v = V2 { x: 0, y: 1 }; return move fn() -> V2 { let r = v; v.x += 1; v.y *= 2; return r; }; }
fn text() -> str { let s = ""; let add = fn(t: str) { s = f"{s}{t},"; }; add("a"); add("b"); return s; }
fn vecs() { let v = new_vec<str>(); let add = fn(i: int) { v.push(f"i{i}"); }; for i in 0..3 { add(i); } println(v); v = new_vec(); add(9); println(v); }
fn early(n: int) -> int { let done = 0; let bump = fn() { done += 1; }; { defer bump(); if n > 2 { return n * 10; } } bump(); return done; }
fn deferred() { let n = 0; defer println("n", n); let up = fn() { n += 1; }; defer up(); up(); println("x", n); }
fn fib(n: int) -> int { let memo = make int[50]; let f = fn(k: int) -> int { if k < 2 { return k; } if k < memo.len && memo[k] != 0 { return memo[k]; } let r = f(k-1) + f(k-2); if k < memo.len { memo[k] = r; } return r; }; return f(n); }
fn param(s: str, n: int) -> int { let f = fn() { n += s.len; }; f(); f(); return n; }
fn tup() { let a = 1; let b = 2; let f = fn() { a += b; }; f(); f(); println(a, b); }
fn deep() -> int { let n = 0; let a = fn() { let b = fn() { let c = fn() { n += 1; }; c(); c(); }; b(); n += 10; }; a(); a(); return n; }
fn shadow() -> int { let x = 1; let f = fn(x: int) -> int { let y = x; { let x = 5; y += x; } return y; }; let g = fn() -> int { let x = x + 1; return x; }; return f(10) * 100 + g(); }
fn whil() -> int { let i = 0; let next = fn() -> bool { i += 1; return i < 5; }; while next() { } return i; }
fn pick(b: bool, k: int) -> closure(int) -> int { if b { return move fn(x: int) -> int => x + k; } return fn(x: int) -> int => x; }
fn main() {
  println(find_first([5, 6, 7], 7), find_first([5], 1));
  let a = make_acc(); a(3); println(a(4), a(-1));
  let s = state(); s(); println(s(), s());
  println(text()); vecs(); println(early(1), early(5)); deferred(); println(fib(40)); println(param("abc", 1)); tup(); println(deep(), shadow(), whil());
  println(pick(true, 5)(1), pick(false, 5)(1));
  let t = Tree.Node(new Pair { l: Tree.Leaf(1), r: Tree.Leaf(2) });
  let sum = fn(t: Tree) -> int { match t { Tree.Leaf(n) => { return n; } Tree.Node(p) => { return sum(p.l) + sum(p.r); } } };
  let k = 7; let sumk = fn(t: Tree) -> int { match t { Tree.Leaf(n) => { return n + k; } Tree.Node(p) => { return sumk(p.l) + sumk(p.r); } } };
  println(sum(t), sumk(t));
  let c = a; println(c(1));
  let o = Some(3); let h = fn() -> int { if let Some(x) = o { return x; } return 0; }; println(h());
}
test "closure in a test" { let n = 0; let f = fn() { n += 1; }; f(); f(); assert(n == 2); }
"##, r##"2 -1
7 -1
V2 { x: 1, y: 2 } V2 { x: 2, y: 4 }
a,b,
["i0", "i1", "i2"]
["i9"]
2 50
x 1
n 2
102334155
7
5 2
24 1502 5
6 1
3 17
7
3
"##);
}

#[test]
fn a_move_closure_has_its_own_copy_of_shared_variables() {
    good("closures_shared", r##"
fn main() { let n = 1;
 let f = fn() { let g = move fn() -> int { n += 1; return n; }; println(g(), g()); n += 10; };
 f(); f(); println(n);
 let s = "a"; let t = f"b{n}";
 let h = move fn() -> str { t = f"{t}!"; return t.clone(); };
 println(h(), h());
}
"##, r##"2 3
12 13
21
b21! b21!!
"##);
}

#[test]
fn closures_in_fields_and_maps_are_replaced() {
    good("closures_fields", r##"
struct Btn { own on: closure(int) -> void; id: int; }
struct Ui { own all: *Vec<*Btn>; }
fn main() { let hits = 0; let ui = new Ui { all: new_vec<*Btn>() };
 for i in 0..5 { ui.all.push(new Btn { on: fn(x: int) { hits += x * i; }, id: i }); }
 for b in ui.all { b.on(b.id); } println(hits);
 ui.all[2].on = fn(x: int) { hits = -1; }; ui.all[2].on(1); println(hits);
 let m = new_map<str, closure(int) -> int>(); let names = ["a", "b"];
 for n in names { let len = n.len; m.insert(n, move fn(x: int) -> int => x + len); m.insert(n, move fn(x: int) -> int => x * len + 7); }
 println(m["a"](4)); m.remove("a"); println(m.len);
}
"##, r##"30
-1
11
1
"##);
}

#[test]
fn closures_in_options_with_question_mark_and_defer() {
    good("closures_options", r##"
fn mk(n: int) -> Option<closure() -> int> { if n < 0 { return Option.None; } let c = 0; return Option.Some(move fn() -> int { c += n; return c; }); }
fn run(n: int) -> Option<int> { let f = mk(n)?; defer println("deferred", f()); if n == 2 { return Option.Some(f()); } return Option.Some(f() + f()); }
fn main() { println(run(-1), run(2), run(3));
}
"##, r##"deferred 4
deferred 9
None Some(2) Some(9)
"##);
}

#[test]
fn composed_closures_own_each_other() {
    good("closures_compose", r##"
fn compose<A, B, C>(own f: closure(A) -> B, own g: closure(B) -> C) -> closure(A) -> C { return move fn(x: A) -> C => g(f(x)); }
fn main() { let k = 3; let h = compose(fn(x: int) -> float => (x * k) as float / 2.0, fn(y: float) -> str => f"<{y}>"); println(h(5));
 let hh = compose(h, fn(s: str) -> int => s.len); println(hh(5));
}
"##, r##"<7.5>
5
"##);
}

#[test]
fn closures_call_themselves() {
    good("closures_recursion", r##"
fn main() { let fib = fn(n: int) -> int { if n < 2 { return n; } return fib(n - 1) + fib(n - 2); }; println(fib(20));
 let memo = new_map<int, int>(); let calls = 0;
 let f = fn(n: int) -> int { calls += 1; if n < 2 { return n; } if memo.contains(n) { return memo[n]; } let r = f(n - 1) + f(n - 2); memo.insert(n, r); return r; };
 println(f(60), calls);
}
"##, r##"6765
1548008755920 119
"##);
}

#[test]
fn shared_struct_values_and_enum_copies() {
    good("closures_enum_copy", r##"
enum Sh { Circle(float), Named(str), None }
struct P { x: int; y: int; }
fn main() { let e = Sh.Named(f"n{4}"); let p = P { x: 1, y: 2 };
 let f = fn() -> str { match e { Sh.Named(s) => { return s.clone(); } _ => { return "no"; } } };
 let g = fn() { p.x += 5; }; g(); g(); println(f(), p, f()); 
 let q = move fn() -> int => p.x + p.y; p.x = 100; println(q(), p.x);
 let o = move fn() -> str { match e { Sh.Named(s) => { return s.clone(); } _ => { return "no"; } } }; println(o(), o());
}
"##, r##"n4 P { x: 11, y: 2 } n4
13 100
n4 n4
"##);
}

#[test]
fn lists_have_methods_that_take_closures() {
    good("closures_methods", r##"
struct P { own name: str; age: int; }
struct Q { x: int; y: float; }
fn dbl(x: int) -> int { return x * 2; }
fn main() {
  let a = [3, 1, 2]; let k = 10;
  a.each(fn(x: int) { print(x + k, ""); }); println();
  println(a.map(dbl), a.map(fn(x: int) -> str => f"<{x + k}>"), a.map(fn(x: int) -> float => x as float / 2.0));
  println(a.filter(fn(x: int) -> bool => x > 1), a.any(fn(x: int) -> bool => x == k), a.all(fn(x: int) -> bool => x < k), a.count(fn(x: int) -> bool => x < 3), a.find_index(fn(x: int) -> bool => x == 2));
  println(a.fold(0, fn(s: int, x: int) -> int => s + x), a.fold("", fn(s: str, x: int) -> str => f"{s}{x}"), a.fold(0.5, fn(s: float, x: int) -> float => s + x as float));
  let v = a.map(fn(x: int) -> P => P { name: f"n{x}", age: x * k });
  v.sort_by_key(fn(p: P) -> int => p.age); println(v);
  v.sort_by_key(fn(p: P) -> float => -(p.age as float)); println(v);
  let names = v.map(fn(p: P) -> str => p.name); println(names, names.len);
  println(v.filter(fn(p: P) -> bool => p.age > k), v.count(fn(p: P) -> bool => p.age > k));
  let total = 0; v.each(fn(p: P) { total += p.age; }); println(total);
  println(names.fold("", fn(s: str, x: str) -> str { if x.len > s.len { return x; } return s; }));
  let longest = names.fold("", fn(s: str, x: str) -> str => s + x); println(longest);
  let q = a.map(fn(x: int) -> Q => Q { x: x, y: 0.5 }); q.sort_by_key(fn(q: Q) -> int => q.x); println(q);
  println(a.map(fn(x: int) -> int[] => [x, k]).map(fn(r: int[]) -> int => r.len));
  let fs = a.map(fn(x: int) -> closure(int) -> int => fn(y: int) -> int => x * y + k);
  println(fs.map(fn(f: closure(int) -> int) -> int => f(2)));
  println(a.map(fn(x: int) -> int => x).filter(fn(x: int) -> bool => x != 1).fold(1, fn(a: int, b: int) -> int => a * b));
  println(names.any(fn(s: str) -> bool => s == "n2"), names.find_index(fn(s: str) -> bool => s == "zz"));
}
"##, r##"13 11 12 
[6, 2, 4] ["<13>", "<11>", "<12>"] [1.5, 0.5, 1]
[3, 2] false true 2 2
6 312 6.5
[P { name: "n1", age: 10 }, P { name: "n2", age: 20 }, P { name: "n3", age: 30 }]
[P { name: "n3", age: 30 }, P { name: "n2", age: 20 }, P { name: "n1", age: 10 }]
["n3", "n2", "n1"] 3
[P { name: "n3", age: 30 }, P { name: "n2", age: 20 }] 2
60
n3
n3n2n1
[Q { x: 1, y: 0.5 }, Q { x: 2, y: 0.5 }, Q { x: 3, y: 0.5 }]
[2, 2, 2]
[16, 12, 14]
6
true -1
"##);
}

#[test]
fn closures_in_methods_use_self() {
    good("closures_self", r##"
struct A { t: int; }
impl A { fn go(self) -> int { let f = fn(s: int) -> int => self.t + s; return f(2); } 
 fn inc(self) { let f = fn() { self.t += 1; }; f(); f(); } }
fn main() { let a = new A { t: 1 }; println(a.go()); a.inc(); println(a.t); let v = A { t: 5 }; v.inc(); println(v.t, v.go());
    let list = new_vec<str>(); list.push("a"); let b = new B<str> { v: list }; println(b.go(), E.X(3).val(4));
}
struct B<T> { own v: *Vec<T>; }
impl<T> B<T> { fn each_plus(self, f: closure(T) -> void) { self.v.each(fn(x: T) { f(x); f(x); }); } fn go(self) -> int { let n = 0; self.each_plus(fn(x: T) { n += 1; }); return n; } }
enum E { X(int), Y }
impl E { fn val(self, k: int) -> int { let f = fn() -> int { match self { E.X(n) => { return n + k; } E.Y => { return k; } } }; return f(); } }
"##, r##"3
3
7 9
2 7
"##);
}

#[test]
fn methods_return_closures() {
    good("closures_curry", r##"
struct Acc { own items: *Vec<str>; total: int; }
impl Acc { fn adder(self) -> closure(str) -> void { return fn(s: str) { self.items.push(f"{s}!"); self.total += s.len; }; }
 fn run(self, n: int) { let add = self.adder(); for i in 0..n { add(f"k{i}"); } } }
fn curry() -> closure(int) -> closure(int) -> closure(int) -> int { return fn(a: int) -> closure(int) -> closure(int) -> int => fn(b: int) -> closure(int) -> int => fn(c: int) -> int => a * 100 + b * 10 + c; }
fn main() { let a = new Acc { items: new_vec<str>(), total: 0 }; a.run(3); println(a.items, a.total); println(curry()(1)(2)(3)); let p = curry()(4); println(p(5)(6), p(7)(8)); }
"##, r##"["k0!", "k1!", "k2!"] 6
123
456 478
"##);
}

#[test]
fn closures_leave_loops_and_functions_early() {
    good("closures_early", r##"
fn sums() -> int { let r = 0; let go = fn(k: int) -> int { if k == 0 { return r; } r += k; return go(k - 1); }; return go(1000); }
fn owned_ret(k: int) -> str { let mk = fn(i: int) -> str { if i > k { return "lit"; } return f"n{i}"; }; let a = mk(1); let b = mk(9); return a + b; }
fn take(own s: str, f: closure(str) -> str) -> str { let r = f(s); return f"{r}/{s}"; }
fn maybe(f: closure(int) -> Result<int, str>) -> Result<int, str> { let a = f(1)?; let b = f(a)?; return Ok(a + b); }
fn loops() {
    let n = 0; let xs = make int[100]; let i = 0; while i < 100 { let j = i; let f = fn() { n += j; if j % 7 == 0 { return; } n += 1; }; f(); if i == 50 { break; } if i % 2 == 0 { i += 3; continue; } i += 1; } println(n, i);
 for x in xs { let g = fn() -> int { n += x; return n; }; if g() > 3 { break; } } println(n);
}
fn main() {
    println(sums(), owned_ret(3));
    let pre = f"p{2}";
    println(take(f"q{1}", fn(s: str) -> str => s), take(f"q{1}", fn(s: str) -> str => f"{pre}{s}"));
    let lim = 5;
    println(maybe(fn(x: int) -> Result<int, str> { if x > lim { return Err(f"big {x}"); } return Ok(x + 2); }));
    println(maybe(fn(x: int) -> Result<int, str> { if x > 2 { return Err(f"big {x}"); } return Ok(x + lim); }));
    loops();
}
"##, r##"500500 n1lit
q1/q1 p2q1/q1
Ok(8)
Err("big 6")
2517 100
2517
"##);
}

#[test]
fn slices_own_enums_with_closures() {
    good("closures_enum_rows", r##"
enum Act { Run(closure() -> int), Say(str), Nop }
fn main() { let s = f"abc{1}"; let k = 4;
 let o = make Option<closure() -> int>[2]; o[0] = Option.Some(move fn() -> int => s.len);
 if let Some(f) = o[0] { println(f()); } o[0] = Option.None; println(o[0].is_none());
 let t = f"xy{1}"; let a = [Act.Run(move fn() -> int => t.len + k), Act.Say(f"say{2}"), Act.Nop];
 for x in a { match x { Act.Run(f) => { println(f()); } Act.Say(m) => { println(m); } Act.Nop => { println("nop"); } } } println(a);
 a[0] = Act.Nop; let fs = [fn() -> int => k, fn() -> int => k * 2]; let g = move fs[1]; println(g(), fs[0]());
}
"##, r##"4
true
7
say2
nop
[Run(closure), Say("say2"), Nop]
8 4
"##);
}
