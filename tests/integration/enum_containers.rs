//! Containers and handles of the standard library with enums that have no
//! variant 0. What they hand out is always a variant. The memory behind them is
//! not, and neither is what a program makes them read from a `ptr`.
use super::prover_audit::{proves, refuses, traps};

const HEAD: &str = r#"
import std.thread;
import std.sort;
import std.strbuf;
enum E { A = 5, B = 9 }
struct Q { e: E; own name: str; }
fn n(e: E) -> int { return match e { E.A => 5, E.B => 9 }; }
fn q(name: str) -> Q { return Q { e: E.B, name: name + "!" }; }
"#;

/// Each program matches a number that is no variant.
#[test]
fn unfilled_memory_of_containers_holds_no_variants() {
    for (name, main) in [
        ("vec", "let v = new_vec<E>(); v.push(E.B); println(n(v.data[3]));"),
        ("map_values", "let m = new_map<int, E>(); m[1] = E.B; for i in 0..m.cap { println(n(m.vals[i])); }"),
        ("map_keys", "let m = new_map<E, int>(); m[E.B] = 1; for i in 0..m.cap { println(n(m.keys[i])); }"),
        ("map_alias", "let m = new_map<int, E>(); m[1] = E.B; let vals = m.vals; println(n(vals[2]));"),
        ("map_removed", "let m = new_map<int, Q>(); m[1] = q(\"a\"); m[2] = q(\"b\"); m.remove(1); println(n(m.vals[3].e));"),
        ("set", "let s = new_set<E>(); s.insert(E.B); for i in 0..s.map.cap { println(n(s.map.keys[i])); }"),
        ("closure", "for e in [1].map(fn(x: int) -> E { let a = make E[2]; return a[x]; }) { println(n(e)); }"),
        ("text", "let b = strbuf.new_strbuf(); b.append(\"0123456789abcdef\"); let p = b.data as *E; println(n(p[0]));"),
        ("mutex", "let m = thread.new_mutex<Q>(q(\"a\")); { let g = m.lock(); let t = move g.value; println(t.name); } let g = m.lock(); println(n(g.value.e));"),
    ] {
        refuses(&format!("enum_in_{name}"), "E0319", &format!("{HEAD}fn main() {{ {main} }}\n"));
    }
    // Without strict mode the check stays in the program.
    let map = "fn main() { let m = new_map<int, E>(); m[1] = E.B; for i in 0..m.cap { println(n(m.vals[i])); } }";
    traps("enum_in_map_runs", &format!("{HEAD}{map}\n"), "9\n");
    let set = "fn main() { let s = new_set<E>(); s.insert(E.B); for i in 0..s.map.cap { println(n(s.map.keys[i])); } }";
    traps("enum_in_set_runs", &format!("{HEAD}{set}\n"), "9\n");
}

/// The library reads what a `ptr` of the program leads to.
#[test]
fn values_that_the_library_makes_from_a_ptr_can_be_anything() {
    let start = "let a = make int[4]; a[0] = 7;";
    for (name, code, main) in [
        ("receive", "E0319", "if let Some(e) = thread.receive<E>(a.ptr as ptr, false, \"here\") { println(n(e)); }"),
        ("inside", "E0319", "if let Some(x) = thread.receive<Q>(a.ptr as ptr, false, \"here\") { println(n(x.e)); }"),
        ("behind", "E0319", "let out = thread.finish_job<int, E>(a.ptr as ptr); println(n(out.value));"),
        ("function", "E0409", "if let Some(f) = thread.receive<fn(int) -> int>(a.ptr as ptr, false, \"here\") { println(f(2)); }"),
    ] {
        refuses(&format!("raw_{name}"), code, &format!("{HEAD}fn main() {{ {start} {main} }}\n"));
    }
}

/// The place of the value in a `Mutex` or a `Channel` is out of reach.
#[test]
fn handles_do_not_show_their_memory() {
    for (name, main) in [
        ("channel", "let c = thread.new_channel<E>(2); let p = thread.c_channel_place(c.core) as **E; println(n(p[0][1]));"),
        ("mutex", "let m = thread.new_mutex<E>(E.B); let p = m.core as *E; println(n(p[0]));"),
    ] {
        refuses(&format!("inside_{name}"), "E0420", &format!("{HEAD}fn main() {{ {main} }}\n"));
    }
}

/// The casts and the zeroed arrays inside the library say nothing about these.
#[test]
fn what_the_library_hands_out_is_a_variant() {
    for (name, main, expected) in [
        ("map", "let m = new_map<E, E>(); m[E.B] = E.A; println(n(m[E.B])); for k, e in m { println(n(k), n(e)); }
            for (let i = m.first(); i >= 0; i = m.next(i)) { println(n(m.key_at(i)), n(m.value_at(i))); }", "5\n9 5\n9 5\n"),
        ("set", "let s = new_set<E>(); s.insert(E.B); for (let i = s.first(); i >= 0; i = s.next(i)) { println(n(s.item_at(i))); }", "9\n"),
        ("sort", "let a = [E.B, E.A]; a.sort_by(fn(x: E, y: E) -> int { return n(x) - n(y); }); println(n(a[0]), n(a[1]));", "5 9\n"),
        ("mutex", "let m = thread.new_mutex<E>(E.B); let g = m.lock(); println(n(g.value)); g.value = E.A; println(n(g.value));", "9\n5\n"),
        ("channel", "let c = thread.new_channel<E>(2); c.send(E.B); c.close(); if let Some(e) = c.recv() { println(n(e)); }
            if let Some(e) = c.recv() { println(n(e)); } else { println(\"none\"); }", "9\nnone\n"),
        ("join", "let t = thread.spawn(fn() -> E { return E.B; }); println(n(t.join()));", "9\n"),
        ("parallel", "for e in thread.parallel_map<int, E>(3, 1, fn(s: int, i: int) -> E { return E.B; }) { println(n(e)); }", "9\n9\n9\n"),
    ] {
        proves(&format!("enum_from_{name}"), &format!("{HEAD}fn main() {{ {main} }}\n"), expected);
    }
    // Another enum in the same program: sorting shapes says nothing about it.
    proves("enum_beside_sort", "
import std.sort;
interface Shape { fn area(self) -> int; }
struct Square { side: int; }
enum Color { Red = 1, Green = 2 }
impl Shape for Square { fn area(self) -> int { return self.side; } }
impl Shape for Color { fn area(self) -> int { return match self { Color.Red => 50, Color.Green => 60 }; } }
fn main() {
    let v = new_vec<Shape>();
    v.push(Color.Green);
    v.push(new Square { side: 3 });
    sort.sort_vec_by(v, fn(a: Shape, b: Shape) -> int => a.area() - b.area());
    println(v[0].area(), v[1].area());
}
", "3 60\n");
}
