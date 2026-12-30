//! Interfaces: implementations, bounds, values of an interface and contracts.

use super::backend_audit::check_all;
use super::memory_audit::{rejected, runs};
use super::*;
use qed::prover::VerifyMode;

const HEAD: &str = r#"
interface Shape {
    fn area(self, scale: int) -> int requires scale > 0 ensures result >= 0;
    fn name(self) -> str;
    fn grow(self);
    fn finish(own self) -> str;
}
struct Circle { own tag: str; r: int; }
struct Square { a: int; }
enum Mark { Dot, Text(str) }
impl Shape for Circle {
    fn area(self, by: int) -> int { if self.r < 0 { return 0; } return self.r; }
    fn name(self) -> str { return self.tag; }
    fn grow(self) { self.r = 8; }
    fn finish(own self) -> str { return move self.tag; }
}
impl Shape for Square {
    fn area(self, scale: int) -> int requires scale > 0 ensures result == 4 { return 4; }
    fn name(self) -> str { return f"square {self.a}"; }
    fn grow(self) { self.a = 2; }
    fn finish(own self) -> str { return "done"; }
}
impl Shape for Mark {
    fn area(self, scale: int) -> int { return 0; }
    fn name(self) -> str { match self { Mark.Dot => { return "dot"; } Mark.Text(s) => { return s; } } }
    fn grow(self) { }
    fn finish(own self) -> str { return "mark"; }
}
fn circle(i: int) -> *Circle { return new Circle { tag: f"c{i}", r: i }; }
fn build(i: int) -> Shape {
    if i == 0 { return circle(3); }
    if i == 1 { return new Square { a: 1 }; }
    return Mark.Text(f"m{i}");
}
fn show(s: Shape) -> int { s.grow(); println(s.name()); return s.area(1); }
"#;

/// The same output from every backend, and nothing leaks.
fn all(name: &str, body: &str, expected: &str) {
    let source = format!("{HEAD}{body}");
    runs(name, &source, expected);
    check_all(&format!("{name}_modes"), &source, expected);
}

#[test]
fn values_own_or_borrow_their_objects() {
    all("interface_values", r#"
fn pick(a: Shape, b: Shape, first: bool) -> Shape { if first { return a; } return b; }
fn main() {
    let list = new_vec<Shape>();
    for i in 0..3 { list.push(build(i)); }
    for s in list { println(show(s)); }
    let c = circle(7); let m = Mark.Text(f"lent{1}");
    println(show(c), show(m), c.r, m, show(circle(1)));
    println(pick(c, circle(2), true), pick(c, circle(2), false), c == c);
    let call = fn(s: Shape) -> int { return s.area(2); }; println(call(c));
    list.push(c);
    println(list.clone().len, list.pop().finish(), list);
    let s: Shape = build(0); println(s == list[0], s); s = new Square { a: 5 }; println(s, s.finish());
    for k in 0..4 { let t = build(k); if k == 1 { continue; } if k == 2 { return; } println(t.name()); }
}"#, "c3\n8\nsquare 2\n4\nm2\n0\nc7\nlent1\nc1\n8 0 8 Text(\"lent1\") 8\nCircle { tag: \"c7\", r: 8 } Circle { tag: \"c2\", r: 2 } true\n8\n4 c7 [Circle { tag: \"c3\", r: 8 }, Square { a: 2 }, Text(\"m2\")]\nfalse Circle { tag: \"c3\", r: 3 }\nSquare { a: 5 } done\nc3\n");
}

#[test]
fn values_live_in_containers_and_in_each_other() {
    all("interface_places", r#"
struct Pair { own a: Shape; own b: Option<Shape>; own rest: (Shape, int); }
enum Slot { Empty, Full(Shape), Both((Shape, str)) }
impl Shape for Pair {
    fn area(self, scale: int) -> int { return self.a.area(scale); }
    fn name(self) -> str { return "<" + self.a.name() + ">"; }
    fn grow(self) { self.a.grow(); }
    fn finish(own self) -> str { return self.name(); }
}
fn pair(own a: Shape) -> Shape { return new Pair { a: a, b: None, rest: (Mark.Dot, 1) }; }
fn load(i: int) -> Result<Shape, str> { if i > 1 { return Err(f"no {i}"); } return Ok(build(i)); }
fn two(i: int) -> Result<int, str> { let a = load(i)?; let b = load(i + 1)?; return Ok(a.area(1) + b.area(1)); }
fn main() {
    let deep = pair(pair(circle(5))); println(show(deep), deep.clone().finish());
    let p = new Pair { a: build(1), b: Some(build(0)), rest: (circle(6), 2) };
    p.a = circle(9); p.rest = (Mark.Dot, 3); let b = move p.b; println(b, p);
    let m = new_map<str, Shape>(); m["x"] = circle(1); m["y"] = pair(Mark.Dot); m["x"] = build(2);
    for k, v in m { println(k, v.name()); } println(m.get("x"), m.get("z"));
    let slots: Slot[] = [Slot.Empty, Slot.Full(circle(4)), Slot.Both((Mark.Dot, f"t{1}"))];
    for s in slots { match s { Slot.Full(x) => { println(x.area(1)); } Slot.Both((x, t)) => { println(x.name(), t); } Slot.Empty => { println("empty"); } } }
    let row: Shape[] = [circle(1), new Square { a: 3 }]; row[0] = Mark.Text(f"r{1}"); println(row, two(0), two(1));
}"#, "<<c5>>\n8 <<c5>>\nSome(Circle { tag: \"c3\", r: 3 }) Pair { a: Circle { tag: \"c9\", r: 9 }, b: None, rest: (Dot, 3) }\nx m2\ny <dot>\nSome(Text(\"m2\")) None\nempty\n4\ndot t1\n[Text(\"r1\"), Square { a: 3 }] Ok(7) Err(\"no 2\")\n");
}

#[test]
fn bounds_are_static() {
    all("interface_bounds", r#"
interface Ordered { fn before(self, other: *Self) -> bool; }
interface Sized { fn size(self) -> int; }
impl Ordered for Circle { fn before(self, other: *Circle) -> bool { return self.r < other.r; } }
impl Sized for Circle { fn size(self) -> int { return self.r * 10; } }
struct Box<T: Sized> { own value: T; }
impl<T> Sized for Box<T> { fn size(self) -> int { return self.value.size() + 1; } }
fn least<T: Ordered + Sized>(a: T, b: T) -> int { if a.before(b) { return a.size(); } return b.size(); }
fn size<T: Sized>(x: T) -> int { return x.size(); }
fn name<T: Shape>(x: T) -> str { return x.name(); }
interface unused { fn nothing(self, unused: int) -> int; }
fn none(v: *Vec<unused>) -> int { let t = 0; for x in v { t += x.nothing(1); } return t; }
fn main() {
    println(least(circle(4), circle(2)), size(new Box<*Circle> { value: circle(3) }));
    let s: Shape = build(1); let interface = 1;
    println(name(s), name(circle(1)), name(Mark.Dot), none(new_vec<unused>()), interface);
}"#, "20 31\nsquare 1 c1 dot 0 1\n");
}

#[test]
fn implementations_come_from_many_modules() {
    let dir = TestDir(temp_test_dir("interface_modules"));
    for (file, text) in [
        ("shape.qed", r#"
interface Shape { fn area(self) -> int ensures result >= 0; fn meets(self, other: Shape, at: Point) -> int; }
struct Point { x: int; }
fn total(list: Shape[]) -> int { let t = 0; for s in list { t += s.area(); } return t; }
fn larger<T: Shape>(a: T, b: T) -> int { if a.area() > b.area() { return a.area(); } return b.area(); }"#),
        ("circle.qed", r#"
import "shape.qed" as shape;
struct Item { own tag: str; r: int; }
impl shape.Shape for Item {
    fn area(self) -> int { if self.r < 0 { return 0; } return self.r; }
    fn meets(self, other: shape.Shape, at: shape.Point) -> int { return self.r + other.area() + at.x; }
}
fn build(r: int) -> shape.Shape { return new Item { tag: f"c{r}", r: r }; }"#),
        ("group.qed", r#"
import "shape.qed" { Shape, Point };
struct Item { own parts: *Vec<Shape>; }
impl Shape for Item {
    fn area(self) -> int { let t = 0; for s in self.parts { t += s.area(); if t < 0 { return 0; } } return t; }
    fn meets(self, with: Shape, p: Point) -> int { return with.area() + p.x; }
}"#),
        ("main.qed", r#"
import "shape.qed" { Shape, Point, total, larger };
import "circle.qed" as circle;
import "group.qed" as group;
fn main() {
    let g = new group.Item { parts: new_vec<Shape>() }; g.parts.push(circle.build(3)); g.parts.push(circle.build(4));
    let list: Shape[] = [g, circle.build(5)];
    println(list, total(list), larger(list[0], list[1]));
    for s in list { println(s.meets(list[1], Point { x: 100 })); }
}"#),
    ] {
        fs::write(dir.0.join(file), text).unwrap();
    }
    for codegen in [qed::backend::Codegen::C, qed::backend::Codegen::Asm] {
        let actual = compile_and_run(&dir.0, "main.qed", BuildOptions { codegen, ..BuildOptions::default() });
        let expected = "[Item { parts: [Item { tag: \"c3\", r: 3 }, Item { tag: \"c4\", r: 4 }] }, Item { tag: \"c5\", r: 5 }] 12 7\n105\n110\n";
        assert_eq!(actual, (0, expected.into()));
    }
}

const TALLY: &str = r#"
interface Tally { fn next(self, by: int) -> int requires by > 0 && by < 9 ensures result >= by; }
struct One { n: int; }
struct Two { n: int; }
"#;

#[test]
fn contracts_hold_for_every_implementation() {
    let one = "impl Tally for One { fn next(self, step: int) -> int { self.n = 3; return step; } }";
    let two = "impl Tally for Two { fn next(self, by: int) -> int ensures result == by + 1 { return by + 1; } }";
    let dir = TestDir(temp_test_dir("interface_strict"));
    let entry = dir.0.join("main.qed");
    let main = "fn main() { let t: Tally = new Two { n: 1 }; let x = t.next(4); prove(x >= 4); let c = new Two { n: 1 }; prove(c.next(2) == 3); }";
    fs::write(&entry, format!("{TALLY}{one}{two}{main}")).unwrap();
    qed::verify_file(&entry, VerifyMode::Strict, true).unwrap_or_else(|e| panic!("{e}"));

    for (name, code, body, part) in [
        ("broken", "E0401", "impl Tally for One { fn next(self, by: int) -> int { return 0; } } fn main() {}", "One.next"),
        ("elsewhere", "E0401", "impl One { fn next(self, by: int) -> int { return 0; } } impl Tally for One {} fn main() {}", "One.next"),
        ("caller", "E0402", &format!("{one} fn main() {{ let t: Tally = new One {{ n: 1 }}; println(t.next(0)); }}"), "Tally.next"),
        ("inherited", "E0402", &format!("{one} fn main() {{ println((new One {{ n: 1 }}).next(0)); }}"), "One.next"),
        ("stronger", "E0326", "impl Tally for One { fn next(self, by: int) -> int requires by > 5 { return by; } } fn main() {}", "requires more than the interface 'Tally': `by > 5`"),
        ("object", "E0327", "interface Bad { fn f(self) ensures self.n > 0; } fn main() {}", "'self' cannot stand in the contract"),
    ] {
        rejected(&format!("interface_{name}"), &format!("{TALLY}{body}"), code, &[part]);
    }
    // `Two` promises more than the interface, but a caller of `Tally` cannot
    // use it. The program does not fail, so this is no counterexample.
    let closed = format!("{TALLY}{two} fn f(t: Tally) {{ prove(t.next(1) == 2); }} fn main() {{ f(new Two {{ n: 1 }}); }}");
    fs::write(&entry, closed).unwrap();
    let error = qed::verify_file(&entry, VerifyMode::Strict, true).err().expect("only the interface contract counts");
    assert_eq!(error.code, "E0400", "{error}");
    // The value and the variable are the same object.
    let alias = format!("{TALLY}{one} fn f(t: Tally, o: *One) {{ o.n = 1; let x = t.next(1); prove(o.n == 1); }} fn main() {{ let o = new One {{ n: 1 }}; f(o, o); }}");
    fs::write(&entry, alias).unwrap();
    assert!(qed::verify_file(&entry, VerifyMode::Strict, true).is_err());
}

#[test]
fn wrong_uses_are_errors() {
    let one = "interface Unit { fn size(self) -> int; fn put(self, own s: str); }";
    for (name, text, code, part) in [
        ("missing", "struct A { n: int; } impl Unit for A { fn size(self) -> int { return 1; } } fn main() {}", "E0326", "missing: `fn put(self, own s: str)`"),
        ("mismatch", "struct A { n: int; } impl Unit for A { fn size(self) -> str { return \"\"; } fn put(self, own s: str) {} } fn main() {}", "E0326", "the interface wants `fn size(self) -> int`, found `fn size(self) -> str`"),
        ("own", "struct A { n: int; } impl Unit for A { fn size(self) -> int { return 1; } fn put(self, s: str) {} } fn main() {}", "E0326", "'A.put' does not fit the interface 'Unit'"),
        ("extra", "struct A { n: int; } impl Unit for A { fn other(self) {} } fn main() {}", "E0326", "has no method 'other'"),
        ("unknown", "struct A { n: int; } impl Units for A { } fn main() {}", "E0307", "unknown interface 'Units'"),
        ("plain", "impl Unit for int { } fn main() {}", "E0326", "'int' is not a struct or an enum of this module"),
        ("body", "interface B { fn f(self) { } } fn main() {}", "E0233", "a method of an interface has no body"),
        ("static", "interface B { fn f(n: int); } fn main() {}", "E0233", "needs an object"),
        ("self_type", "interface B { fn f(self, o: *Self); } fn g(b: B) {} fn main() {}", "E0327", "can only be a bound"),
    ] {
        rejected(&format!("interface_{name}"), &format!("{one}{text}"), code, &[part]);
    }
    for (name, body, code, part) in [
        ("no_impl", "let s: Shape = new Other { n: 1 };", "E0301", "write `impl Shape for Other"),
        ("no_bound", "bound(new Other { n: 1 });", "E0326", "'Other' does not have the interface 'Shape'"),
        ("number", "bound(3);", "E0326", "'int' cannot have the interface 'Shape'"),
        ("generic", "let s: Shape = new Box<int> { v: 1 };", "E0301", "a generic type like 'Box<int>' works only through a bound"),
        ("by_value", "let s: Shape = Circle { tag: \"\", r: 1 };", "E0301", "create it with `new Circle"),
        ("null", "let s: Shape = null;", "E0301", "Option<Shape>"),
        ("variant", "let s = build(1); match s { Shape.Circle(c) => {} _ => {} }", "E0327", "its values have no variants"),
        ("moved", "let c = circle(1); let s: Shape = c; println(c.r);", "E0406", "use of moved value 'c'"),
        ("lent", "let c = circle(1); eat(c);", "E0406", "borrowed from 'c'"),
        ("outlives", "} fn local() -> Shape { let c = circle(1); return same(c);", "E0406", "borrowed from local 'c'"),
        ("taken", "let h = new Holder { s: circle(1) }; let s = move h.s;", "E0406", "store an `Option<Shape>`"),
        ("replaced", "let c = circle(1); let t = c.tag; rename(c); println(t);", "E0406", "may release this part of 'c'"),
    ] {
        let extra = r#"
struct Other { n: int; } struct Box<T> { v: T; } struct Holder { own s: Shape; }
interface Named { fn rename(self); } impl Named for Circle { fn rename(self) { self.tag = f"new{1}"; } }
impl<T> Shape for Box<T> { fn area(self, k: int) -> int { return 1; } fn name(self) -> str { return "b"; } fn grow(self) {} fn finish(own self) -> str { return "b"; } }
fn bound<T: Shape>(s: T) {} fn eat(s: Shape) { println(s.finish()); } fn rename(n: Named) { n.rename(); }
fn same(s: Shape) -> Shape { return s; }"#;
        rejected(&format!("interface_{name}"), &format!("{HEAD}{extra}\nfn main() {{ {body} }}"), code, &[part]);
    }
}

#[test]
fn module_variables_and_narrow_numbers() {
    let head = r#"
interface Wave { fn at(self, shift: i8) -> f32; fn code(self) -> u16; fn reset(self); }
struct Tone { own name: str; level: f32; }
let current: Wave = new Tone { name: "first", level: 1.5 };
impl Wave for Tone {
    fn at(self, shift: i8) -> f32 { return self.level + (shift as f32); }
    fn code(self) -> u16 { return 65535; }
    fn reset(self) { current = new Tone { name: "reset", level: 0.0 }; println(self.name); }
}
"#;
    let body = r#"
fn main() {
    println(current.at(-3), current.code());
    current = new Tone { name: f"tone {2}", level: 4.0 };
    println(current);
    let t = new Tone { name: "x", level: 0.5 };
    t.reset();
    println(current);
}
"#;
    all("interface_variables", &format!("{head}{body}"), "-1.5 65535\nTone { name: \"tone 2\", level: 4 }\nx\nTone { name: \"reset\", level: 0 }\n");
    // The call frees the object and then prints its name.
    let freed = format!("{head}fn main() {{ current.reset(); }}");
    rejected("interface_reset", &freed, "E0406", &["may release 'current'"]);
}

/// A thread may get a value only if every type behind the interface may cross.
#[test]
fn values_cross_to_threads_only_when_every_type_may() {
    let head = r#"
import std.thread { spawn, parallel_map };
interface Job { fn cost(self) -> int; fn run(self); }
struct Task { own name: str; left: int; }
impl Job for Task { fn cost(self) -> int { return self.left; } fn run(self) { self.left -= 1; } }
fn work(job: Job) -> int { job.run(); return job.cost(); }
fn price(job: Job, i: int) -> int { return job.cost() * i; }
fn task(n: int) -> Job { return new Task { name: f"task {n}", left: n }; }
"#;
    let body = "fn main() { let job = task(4); println(parallel_map(3, job, price)); println(spawn(move fn() -> int => work(job)).join(), spawn(fn() -> Job => task(7)).join()); }";
    runs("interface_threads", &format!("{head}{body}"), "[0, 4, 8]\n3 Task { name: \"task 7\", left: 7 }\n");
    let start = "fn main() { let job = task(4); let t = spawn(move fn() -> int => work(job)); println(t.join()); }";
    for (name, body, code, part) in [
        ("moved", "fn main() { let job = task(4); let t = spawn(move fn() -> int => work(job)); job.run(); println(t.join()); }".to_string(), "E0406", "use of moved value 'job'"),
        ("plain", format!("struct Cell {{ n: int; }} struct View {{ at: *Cell; }} impl Job for View {{ fn cost(self) -> int {{ return self.at.n; }} fn run(self) {{}} }} {start}"), "E0420", "the field 'at' of 'View'"),
        ("variable", format!("let runs = 0; struct Count {{ n: int; }} impl Job for Count {{ fn cost(self) -> int {{ return 0; }} fn run(self) {{ runs += 1; }} }} {start}"), "E0421", "'Count.run' runs in another thread"),
        ("shared", "fn both(job: Job, i: int) -> int { job.run(); return i; } fn main() { println(parallel_map(3, task(4), both)); }".to_string(), "E0422", "'Task.run' changes what the threads"),
    ] {
        rejected(&format!("interface_thread_{name}"), &format!("{head}{body}"), code, &[part]);
    }
}

#[test]
fn closures_take_give_and_capture_values() {
    let head = r#"
fn counter() -> closure() -> str { let s: Shape = circle(5); return move fn() -> str { s.grow(); return f"{s}"; }; }
struct Rule { own size: closure(int) -> int; }
impl Shape for Rule {
    fn area(self, scale: int) -> int { let f = self.size; let n = f(scale); if n < 0 { return 0; } return n; }
    fn name(self) -> str { return "rule"; }
    fn grow(self) {}
    fn finish(own self) -> str { return "ruled"; }
}
"#;
    let body = r#"
fn main() {
    let more = 3;
    let size = fn(s: Shape) -> int => s.area(1) + more;
    let c = circle(4);
    println(size(c), c.tag, size(build(1)));
    println(counter()());
    let shapes = new_vec<Shape>();
    shapes.push(new Rule { size: fn(n: int) -> int => n + more });
    shapes.push(c);
    println(shapes.map(fn(s: Shape) -> int => s.area(2)));
}
"#;
    all("interface_closures", &format!("{head}{body}"), "7 c4 7\nCircle { tag: \"c5\", r: 8 }\n[5, 4]\n");
}
