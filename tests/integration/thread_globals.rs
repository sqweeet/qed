//! Threads and the variables of a module: none of them is reached from another
//! thread, whatever it holds and however the function gets to it.
use super::*;

/// The variable, a statement that reads it and one that changes it.
const VARIABLES: [(&str, &str, &str); 8] = [
    ("let g = 1;", "println(g);", "g = 2;"),
    ("let g: float = 1.5;", "println(g);", "g = 2.5;"),
    ("let g: str = \"a\";", "println(g);", "g = \"b\" + \"c\";"),
    ("let g: *Vec<int> = new_vec();", "println(g.len);", "g.push(1);"),
    ("let g: *Map<str, int> = new_map();", "println(g.len);", "g.insert(\"a\", 1);"),
    ("let g: Option<int> = Option.Some(1);", "match g { Some(n) => { println(n); } None => {} }", "g = Option.None;"),
    ("let g: *Big = new Big { name: \"a\", n: 1 };", "println(g.n);", "g.n = 2;"),
    ("fn one(n: int) { println(n); }\nlet g: fn(int) -> void = one;", "let h = g; h(1);", "g = one;"),
];

/// How `touch()` runs in another thread. `via` is the call that leads to it.
const STARTS: [&str; 7] = [
    "fn body(n: int) { VIA }\nfn main() { let t = start_with(body, 1); t.join(); }",
    "fn body(n: int) -> int { VIA return n; }\nfn main() { println(spawn_with(body, 1).join()); }",
    "fn body(n: int, i: int) { VIA }\nfn main() { parallel_for(4, 1, body); }",
    "fn body(n: int, i: int) -> int { VIA return i; }\nfn main() { println(parallel_map(4, 1, body).len); }",
    "fn main() { let k = 1; let t = start(move fn() { println(k); VIA }); t.join(); }",
    "fn main() { let k = 1; let f = move fn() -> int { VIA return k; }; println(spawn(f).join()); }",
    "fn main() { let k = 1; parallel_for(4, 1, fn(n: int, i: int) { println(k); VIA }); }",
];

#[test]
fn no_thread_reaches_any_kind_of_module_variable() {
    let mut programs = Vec::new();
    for (variable, read, write) in VARIABLES {
        for used in [read, write] {
            for start in STARTS {
                programs.push(format!("{variable}\n{}", start.replace("VIA", used)));
                let deep = "fn touch() { USE }\nfn between() { touch(); }".replace("USE", used);
                programs.push(format!("{variable}\n{deep}\n{}", start.replace("VIA", "between();")));
                let value = "fn touch() { USE }\nfn call(f: fn() -> void) { f(); }".replace("USE", used);
                programs.push(format!("{variable}\n{value}\n{}", start.replace("VIA", "call(touch);")));
            }
        }
    }
    let programs: Vec<&str> = programs.iter().map(String::as_str).collect();
    rejects("E0421", &programs);
}

#[test]
fn contracts_and_functions_that_c_calls_count_as_uses() {
    rejects("E0421", &[
        r#"let g = 1;
fn h(n: int) requires g >= n { println(n); }
fn f(n: int) { h(n); }
fn main() { let t = start_with(f, 1); g = 7; t.join(); }"#,
        r#"let g = 1;
fn h(n: int) -> int ensures result >= g { return n + 100; }
fn f(n: int) -> int { return h(n); }
fn main() { let t = spawn_with(f, 1); g = 7; println(t.join()); }"#,
        r#"let g = 1;
extern fn qsort(p: ptr, n: int, s: int, c: fn(ptr, ptr) -> int);
fn compare(a: ptr, b: ptr) -> int { g += 1; return 0; }
fn f(n: int) { let v = make int[4]; qsort(v.ptr as ptr, 4, 8, compare); }
fn main() { let t = start_with(f, 1); g = 7; t.join(); }"#,
    ]);
}

#[test]
fn a_thread_gets_no_borrow_of_a_module_variable() {
    let big = "let g: *Big = new Big { name: \"a\", n: 1 };";
    let list = "let g: *Vec<int> = new_vec();\nfn f(v: *Vec<int>) { println(v.len); }";
    let taken = [
        format!("{list}\nfn main() {{ let t = start_with(f, g); g.push(1); t.join(); }}"),
        format!("{list}\nfn main() {{ let v = g; let t = start_with(f, v); g.push(1); t.join(); }}"),
        format!("{list}\nfn get() -> *Vec<int> {{ return g; }}\nfn main() {{ let t = start_with(f, get()); g.push(1); t.join(); }}"),
        format!("{big}\nfn main() {{ let c: *Channel<*Big> = new_channel(2); c.send(g); g.n = 3; }}"),
        format!("{big}\nfn main() {{ let m = new_mutex(g); g.n = 3; println(m.lock().value.n); }}"),
    ];
    rejects("E0406", &taken.each_ref().map(String::as_str));
    let inside = format!("{big}\nfn f(v: *View) {{ v.of.n = 2; }}\nfn main() {{ let t = start_with(f, new View {{ of: g }}); g.n = 3; t.join(); }}");
    rejects("E0420", &[&inside]);
    let changed = "let g: *Vec<int> = new_vec();\nfn f(v: *Vec<int>, i: int) { v.push(i); }\nfn main() { parallel_for(4, g, f); }";
    rejects("E0422", &[changed]);
}

/// Text is copied for the thread, a loop borrows while the main thread waits,
/// and a second handle leads to what a variable holds. Other callbacks of the
/// program do not make the functions of `std/thread` unsafe.
#[test]
fn the_main_thread_shares_its_variables_safely() {
    runs("thread_globals", r#"let title: str = "a";
let list: *Vec<str> = new_vec();
let total: *Mutex<int> = new_mutex(0);
let calls = 0;
fn note(n: int) { calls += n; }
fn each(n: int, f: fn(int) -> void) { f(n); }
fn read(s: str) -> int { let sum = 0; for i in 0..100 { sum += s.len; } return sum; }
fn add(m: *Mutex<int>) { let g = m.lock(); g.value += 1; }
fn look(v: *Vec<str>, i: int) -> int { return if 0 <= i && i < v.len { v[i].len } else { 0 }; }
fn main() {
    each(3, note);
    title = "x" + "yz";
    let t = spawn_with(read, title);
    title = "q" + "r";
    println(t.join(), title);
    list.push("one"); list.push("three");
    let sizes = parallel_map(2, list, look);
    println(sizes[0], sizes[1], list.len);
    let tasks: *Vec<*Task> = new_vec();
    for i in 0..4 { tasks.push(start_with(add, total.clone())); }
    while tasks.len > 0 { let one = tasks.pop(); one.join(); }
    println(total.lock().value, calls);
}"#, "300 qr\n3 5 2\n4 3\n");
}

/// The solver guesses a value that breaks the claim; no run can confirm it,
/// because another thread decides what is in there.
#[test]
fn what_other_threads_decide_is_never_disproven() {
    for body in [
        "fn main() { let a = new_atomic(1); prove(a.load() == a.load()); }",
        "fn f(a: *AtomicInt) { prove(a.load() == 3); }\nfn main() { f(new_atomic(3)); }",
        "fn f(a: *AtomicInt) { a.store(3); let n = a.add(1); prove(n == 4); }\nfn main() { f(new_atomic(3)); }",
        "fn main() { let c: *Channel<int> = new_channel(3); c.send(1); prove(c.len() == 1); }",
        "fn f(c: *Channel<int>) { let x = c.recv().get_or(5); prove(x == 5); }\nfn main() { let c: *Channel<int> = new_channel(1); c.close(); f(c); }",
        "fn f(m: *Mutex<int>) { let g = m.lock(); prove(g.value == 4); }\nfn main() { f(new_mutex(4)); }",
        "fn f(m: *Mutex<int>) { let g = m.lock(); g.value = 4; g.unlock(); let h = m.lock(); prove(h.value == 4); }\nfn main() { f(new_mutex(1)); }",
        "fn id(n: int) -> int { return n; }\nfn main() { let r = spawn_with(id, 4).join(); prove(r == 4); }",
    ] {
        verify(body, VerifyMode::Hybrid).unwrap_or_else(|e| panic!("{body}\n{e}"));
        let error = verify(body, VerifyMode::Strict).expect_err(body);
        assert!(error.to_string().contains("could not be proven"), "{body}\n{error}");
    }
}

/// A call through an interface may run every implementation, so all of them
/// count, and so do the contracts that they add.
#[test]
fn interfaces_reach_the_variables_of_all_implementations() {
    let head = r#"let g: int = 1;
interface Act { fn go(self, n: int) -> int; }
struct A { k: int; }
struct Z { own name: str; }
impl Act for Z { fn go(self, n: int) -> int { return n; } }
"#;
    let uses = "impl Act for A { fn go(self, n: int) -> int { g += n; return n; } }";
    let ensures = "impl Act for A { fn go(self, n: int) -> int ensures result + 100 > g { return n + 5; } }";
    let given = "fn b(a: Act) { println(a.go(1)); }\nfn main() { let a: Act = new A { k: 1 }; let t = start_with(b, a); g = 7; t.join(); }";
    let other = "fn b(n: int) { let a: Act = new Z { name: \"z\" }; println(a.go(n)); }\nfn main() { let t = start_with(b, 1); g = 7; t.join(); }";
    let inside = "fn b(o: Option<Act>) { match o { Some(a) => { println(a.go(1)); } None => {} } }\nfn main() { let a: Act = new A { k: 1 }; let t = start_with(b, Option.Some(a)); g = 7; t.join(); }";
    let bound = "fn call<T: Act>(a: *T) -> int { return a.go(1); }\nfn b(a: *A) { println(call(a)); }\nfn main() { let t = start_with(b, new A { k: 1 }); g = 7; t.join(); }";
    let mut programs = Vec::new();
    for methods in [uses, ensures] {
        for start in [given, other, inside, bound] {
            programs.push(format!("{head}{methods}\n{start}"));
        }
    }
    rejects("E0421", &programs.iter().map(String::as_str).collect::<Vec<_>>());
    let changes = "impl Act for A { fn go(self, n: int) -> int { self.k += n; return n; } }";
    rejects("E0422", &[&format!("{head}{changes}\nfn b(v: *Vec<Act>, i: int) {{ if i >= 0 && i < v.len {{ v[i].go(1); }} }}\nfn main() {{ let v: *Vec<Act> = new_vec(); v.push(new A {{ k: 1 }}); parallel_for(2, v, b); }}")]);
    // Through a bound, only the type itself counts.
    let own = "fn call<T: Act>(a: *T) -> int { return a.go(1); }\nfn b(a: *Z) { println(call(a)); }\nfn main() { let t = start_with(b, new Z { name: \"z\" }); g = 7; t.join(); println(g); }";
    runs("thread_interface", &format!("{head}{uses}\n{own}"), "1\n7\n");
}

#[test]
fn a_borrow_of_a_variable_cannot_hide_in_another_value() {
    let head = "let g: *Big = new Big { name: \"a\", n: 1 };\n";
    for body in [
        "fn b(o: Option<*Big>) { match o { Some(x) => { x.n = 2; } None => {} } }\nfn main() { let t = start_with(b, Option.Some(g)); g.n = 3; t.join(); }",
        "fn b(o: (*Big, int)) { o.0.n = 2; }\nfn main() { let t = start_with(b, (g, 1)); g.n = 3; t.join(); }",
        "fn mk() -> (*Big, int) { return (g, 1); }\nfn main() { let c: *Channel<(*Big, int)> = new_channel(1); c.send(mk()); g.n = 3; }",
        "fn main() { let m: *Mutex<*Big> = new_mutex(new Big { name: \"b\", n: 2 }); m.lock().value = g; g.n = 3; }",
        "fn main() { let m: *Mutex<*Big> = new_mutex(new Big { name: \"b\", n: 2 }); { let l = m.lock(); g = l.value; } println(g.n); }",
    ] {
        rejects("E0406", &[&format!("{head}{body}")]);
    }
    let tuple = "fn b(o: (*Big, int), i: int) { o.0.n = i; }\nfn main() { parallel_for(4, (g, 1), b); }";
    rejects("E0422", &[&format!("{head}{tuple}")]);
}
