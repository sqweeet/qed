//! A variable given to an `own` parameter stays an owner when a later argument
//! needs statements of its own: `if` and `match` with a value, `?`.
use super::*;
use backend_audit::check_all;

const GIVEN: &str = r#"
struct Bag { own items: *Vec<str>; n: int; }
struct Row { own name: str; n: int; }
fn bag(own items: *Vec<str>, n: int) -> *Bag { return new Bag { items: items, n: n }; }
fn two(own a: *Bag, own b: *Bag, n: int) -> int { return a.n + b.n + n; }
fn row(own r: Row, n: int) -> int { return r.n + r.name.len + n; }
fn words(own w: str[], n: int) -> str[] { return if n > 0 { move w } else { [] }; }
fn sub(a: int, b: int) -> int { return a - b; }
fn half(n: int) -> Option<int> { return if n % 2 == 0 { Some(n / 2) } else { None }; }
fn list(s: str) -> *Vec<str> { let v: *Vec<str> = new_vec(); v.push(s); return v; }

fn plain(b: bool) -> *Bag { let v = list("a"); return bag(v, if b { 1 } else { 2 }); }
fn early(n: int) -> Option<*Bag> { let v = list("b"); return Some(bag(v, half(n)?)); }
fn nested(k: int) -> *Bag {
  let v = list("c");
  return bag(v, match k { 1 => sub(if k > 0 { 9 } else { 8 }, 2), _ => if k > 5 { 50 } else { 40 } });
}
fn both(b: bool) -> int {
  let x = bag(list("x"), 1); let y = bag(list("y"), 2);
  return two(x, y, if b { x.n } else { y.n * 10 });
}
fn by_value(b: bool) -> int {
  let r = Row { name: "four", n: 5 };
  return row(r, if b { 100 } else { 200 });
}
fn again(b: bool) -> int {
  let n = 0;
  for i in 0..3 { let v = list(f"{i}"); let g = bag(v, if b { i } else { -i }); n += g.n + g.items.len; }
  return n;
}
fn changed(b: bool) -> int {
  let a = 1;
  // The first argument has its value before the second one runs.
  return sub(a, if b { a = 10; a } else { 0 }) + a;
}
fn pointed(b: bool) -> int {
  let p = bag(list("p"), 1); let q = bag(list("q"), 7);
  let r = p;
  return sub(r.n, if b { r = q; r.n } else { 0 });
}
fn main() {
  println(plain(true).n, plain(false).items[0], nested(1).n, nested(6).n, nested(2).n);
  println(match early(8) { Some(g) => g.n, None => 0 }, early(3) == None);
  println(both(true), both(false), by_value(true), by_value(false), again(true), again(false));
  println(words(["a", "b"], if plain(true).n == 1 { 1 } else { 0 }).len);
  println(changed(true), changed(false), pointed(true), pointed(false));
}
"#;

#[test]
fn an_owner_can_be_given_away_before_an_argument_with_statements() {
    check_all("given_operands", GIVEN, "1 a 7 50 40\n4 true\n4 23 109 209 6 0\n2\n1 2 -6 1\n");
}

#[test]
fn an_owner_given_away_twice_is_still_an_error() {
    let source = r#"
struct Bag { own items: *Vec<int>; n: int; }
fn bag(own items: *Vec<int>, n: int) -> *Bag { return new Bag { items: items, n: n }; }
fn main() {
  let v: *Vec<int> = new_vec();
  println(bag(v, if v.len == 0 { bag(v, 1).n } else { 2 }).n);
}
"#;
    memory_audit::rejected("given_twice", source, "E0406", &["'v'"]);
}

const STORED: &str = r#"
enum Kind { Any, Many(*Vec<int>), Name(str) }
struct Pair { own s: str; n: int; }
struct Node { own kind: Kind; own pair: Pair; n: int; }
impl Pair { fn grow(self) -> int { self.n += 1; return 0; } }
fn at(v: *Vec<*Node>, i: int) -> *Node requires i >= 0 && i < v.len { return v[i]; }
fn fill(v: *Vec<*Node>, k: int) {
  let kind = if k > 0 { Kind.Many(new_vec()) } else { Kind.Name(f"n{k}") };
  let pair = Pair { s: f"p{k}", n: k };
  v[0].kind = kind;
  v[0].pair = pair;
  let more = Kind.Name(f"m{k}");
  at(v, 0).kind = more;
}
fn main() {
  let v: *Vec<*Node> = new_vec();
  v.push(new Node { kind: Kind.Any, pair: Pair { s: "", n: 0 }, n: 0 });
  for i in 0..3 { fill(v, i); }
  println(v[0].kind, v[0].pair.s, v[0].pair.n);
  let p = Pair { s: "own", n: 5 };
  let slot = make Pair[2];
  let q = Pair { s: "row", n: 6 };
  slot[p.grow()] = q;
  println(slot[0].s, slot[0].n, p.n);
}
"#;

#[test]
fn a_struct_or_enum_can_be_given_to_a_place_found_by_a_call() {
    check_all("stored_owners", STORED, "Name(\"m2\") p2 2\nrow 6 6\n");
}
