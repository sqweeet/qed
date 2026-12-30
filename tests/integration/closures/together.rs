//! Closures together with interfaces, module variables, threads and structs
//! with the layout of C.

use super::super::memory_audit::rejected;
use super::super::prover_audit::traps;
use super::good;

const JOB: &str = r##"interface Job { fn run(self) -> int; }
struct Call { own f: closure() -> int; }
impl Job for Call { fn run(self) -> int { return self.f(); } }
"##;

const LAYOUTS: &str = r##"extern struct Vec2 { x: f32; y: f32; }
extern struct Color { r: u8; g: u8; b: u8; a: u8; }
extern struct Vertex { at: Vec2; color: Color; }
"##;

#[test]
fn objects_of_an_interface_keep_and_fill_closures() {
    good("closure_objects", &format!("{JOB}{}", r##"fn total(jobs: *Vec<Job>, by: closure(Job) -> int) -> int { return jobs.fold(0, fn(s: int, j: Job) -> int => s + by(j)); }
fn later(own j: Job) -> closure() -> int { return move fn() -> int => j.run(); }
fn main() {
  let name = f"abc{1}"; let n = 0; let k = 10;
  let jobs: *Vec<Job> = new_vec();
  jobs.push(new Call { f: fn() -> int { n += 1; return n; } });
  jobs.push(new Call { f: fn() -> int => name.len * k });
  println(total(jobs, fn(j: Job) -> int => j.run() + k), n);
  let g = later(new Call { f: move fn() -> int => name.len });
  println(g(), g());
}"##), "61 1\n4 4\n");
}

#[test]
fn structs_with_the_layout_of_c_are_captured_by_value() {
    good("closure_layouts", &format!("{LAYOUTS}{}", r##"fn main() {
  let v = Vertex { at: Vec2 { x: 1.5, y: 2.0 }, color: Color { r: 1, g: 2, b: 3, a: 255 } };
  let f = fn(w: Vertex) -> Vertex { w.at.x += v.at.y; w.color.a = v.color.g; return w; };
  println(f(v));
  let set = fn() { v.color.b = 9; v.at.y = 7.0; };
  set();
  let next = move fn() -> Color { v.color.r += 1; return v.color; };
  println(next(), next(), v);
}"##), "Vertex { at: Vec2 { x: 3.5, y: 2 }, color: Color { r: 1, g: 2, b: 3, a: 2 } }\n\
Color { r: 2, g: 2, b: 9, a: 255 } Color { r: 3, g: 2, b: 9, a: 255 } Vertex { at: Vec2 { x: 1.5, y: 7 }, color: Color { r: 1, g: 2, b: 9, a: 255 } }\n");
    traps("closure_layouts", &format!("{LAYOUTS}{}", r##"fn main() -> int { let c = Color { r: 1, g: 2, b: 3, a: 4 }; let f = fn() { c.r = 200; }; f(); prove(c.r == 1); return 0; }"##), "");
}

#[test]
fn threads_take_objects_and_layouts_in_closures() {
    good("closure_threads", &format!("import std.thread {{ spawn, start, new_mutex, parallel_map }};\n{JOB}{LAYOUTS}{}", r##"fn main() {
  let j = new Call { f: move fn() -> int => 6 };
  println(spawn(move fn() -> int => j.run() + 1).join());
  let c = Color { r: 1, g: 2, b: 3, a: 4 };
  let m = new_mutex(c); let h = m.clone();
  start(move fn() { h.lock().value.r = 77; }).join();
  println(m.lock().value);
  let shift: u8 = 3;
  println(parallel_map(3, c, fn(s: Color, i: int) -> int => ((s.g + shift) as int) * i));
}"##), "7\nColor { r: 77, g: 2, b: 3, a: 4 }\n[0, 5, 10]\n");
}

#[test]
fn closures_in_objects_and_threads_keep_the_rules() {
    for (code, text, source) in [
        ("E0406", "borrowed from local 'j'", r##"fn mk() -> closure() -> int { let j: Job = new Call { f: fn() -> int => 1 }; return fn() -> int => j.run(); }
fn main() { println(mk()()); }"##),
        ("E0406", "a variable of a module", r##"let log: *Vec<str> = new_vec();
fn main() { let k = 2; log.push(f"a{k}"); let first = log.get(0); let j: Job = new Call { f: fn() -> int { log.clear(); return k; } }; println(j.run()); println(first); }"##),
        ("E0406", "the closure keeps 'j' for its next call", r##"fn eat(own j: Job) -> int { return j.run(); }
fn main() { let j: Job = new Call { f: fn() -> int => 1 }; let g = move fn() -> int => eat(j); println(g()); }"##),
        ("E0317", "a closure has one owner", r##"fn main() { let k = 1; let j: Job = new Call { f: fn() -> int => k }; let c = j.clone(); println(c.run()); }"##),
        ("E0421", "cannot use a variable of the module", r##"extern fn qsort(p: ptr, n: int, s: int, f: fn(ptr, ptr) -> int);
let calls = 0;
fn cmp(a: ptr, b: ptr) -> int { calls += 1; return 0; }
fn main() { let k = 1; start(move fn() { let a = [3, 2, 1]; qsort(a.ptr as ptr, 3, 8, cmp); println(k); }).join(); println(calls); }"##),
        ("E0422", "parallel_for", r##"fn main() { let c = Color { r: 1, g: 2, b: 3, a: 4 }; parallel_for(4, 0, fn(s: int, i: int) { c.r = 5; }); println(c); }"##),
    ] {
        let source = format!("import std.thread {{ start, parallel_for }};\n{JOB}{LAYOUTS}{source}");
        rejected("closure_objects", &source, code, &[text]);
    }
}

/// The error used to point at line 1: it named the function that the compiler
/// makes to call any closure of the type.
#[test]
fn errors_about_a_closure_in_a_variable_show_the_closure() {
    let main = |rest: &str| format!("import std.thread {{ spawn, parallel_map }};\nfn main() {{\n    let v = [1, 2];\n{rest}\n}}");
    for (code, text, rest) in [
        ("E0422", "'fn at line 5' returns a part", "\n    let g = move fn() -> int[] => v;\n    println(spawn(g).join());"),
        ("E0422", "'fn at line 5' returns a part", "\n    let g = move fn(s: int, i: int) -> int[] => v;\n    println(parallel_map(2, 0, g));"),
        ("E0301", "declare it as `let name: closure() -> int = ...`", "    let f = fn() -> int => 1;\n    f = fn() -> int => v[0];\n    println(f());"),
    ] {
        rejected("closure_places", &main(rest), code, &[text, "5 |"]);
    }
    rejected("closure_places", "import std.thread { spawn };\nlet n = 0;\nfn main() {\n    let k = 1;\n    let g = move fn() -> int { n += k; return n; };\n    println(spawn(g).join());\n}", "E0421", &["'fn at line 5' runs in another thread, so", "5 |"]);
    good("closure_variable", r##"fn main() {
  let s = f"abc{1}";
  let f: closure() -> int = fn() -> int => 1;
  println(f());
  f = fn() -> int => s.len;
  println(f());
}"##, "1\n4\n");
}
