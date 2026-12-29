//! Closures next to tuples, and closures that write while the operands of one
//! expression are read.
use super::super::memory_audit::rejected;
use super::good;

#[test]
fn operands_before_a_writing_closure_keep_their_value() {
    good("closures_operands_bef", r##"
fn two(a: int, b: int, c: int) { println(a, b, c);
    }
struct P { a: int, b: int }
fn main() -> int { let x = 1;
    let f = fn() -> int { x += 10;
    return x;
    };
    let y = x + f();
    println(y);
    two(x, f(), x);
    println(x, f(), x);
    println(f() - x * f());
    let a = [x, f(), x];
    println(a);
    let p = P { a: x, b: f() };
    println(p);
    println(f"{x} {f()} {x}");
    let b = make int[100];
    b[x] = f();
    println(b[71], b[81], b[91]);
    let t = (x, f(), x);
    println(t);
    if x < f() { println("lt");
    } x += f();
    println(x);
    return 0;
    }
"##, r##"12
11 21 21
21 31 31
-2050
[51, 61, 61]
P { a: 61, b: 71 }
71 81 81
0 91 0
(91, 101, 101)
lt
232
"##);
}

#[test]
fn tuples_own_closures() {
    good("closures_tuples_own_c", r##"
fn mk(n: int) -> (closure(int) -> int, str) { let s = f"tag{n}";
    return (move fn(x: int) -> int => x + n + s.len, f"name{n}");
    }
fn main() -> int { let t = mk(3);
    println(t.0(4), t.1);
    let (f, n) = mk(5);
    println(f(1), n);
    let v: *Vec<(str, closure() -> int)> = new_vec();
    for i in 0..4 { let s = f"k{i}";
    let j = i;
    v.push((f"r{i}", move fn() -> int => j * 10 + s.len));
    }
 for i in 0..v.len { println(v[i].0, v[i].1());
    } let p = v.pop();
    println(p.1());
    v.clear();
    return 0;
    }
"##, r##"11 name3
10 name5
r0 2
r1 12
r2 22
r3 32
32
"##);
}

#[test]
fn list_methods_on_tuples() {
    good("closures_list_methods", r##"
fn main() -> int { let a = [(3, f"c{1}"), (1, f"a{1}"), (2, f"b{1}")];
    let calls = 0;
 a.sort_by(fn(x: (int, str), y: (int, str)) -> int { calls += 1;
    return x.0 - y.0;
    });
    println(a, calls > 0);
 let k = 2;
    println(a.map(fn(x: (int, str)) -> int => x.0 * k));
    println(a.count(fn(x: (int, str)) -> bool => x.0 >= k));
    return 0;
    }
"##, r##"[(1, "a1"), (2, "b1"), (3, "c1")] true
[2, 4, 6]
2
"##);
}

#[test]
fn nested_patterns_bind_inside_a_closure() {
    good("closures_nested_patte", r##"
enum E { A(int), B((int, str)) }
fn main() -> int { let a = 1;
    let s = f"s{1}";
    let t = 100;
    let e = E.B((5, f"p{1}"));
 let f = fn(o: Option<(int, int)>) -> int { match o { Some((a, 1)) => { return a + t;
    } Some((x, y)) => { return x + y + a;
    } None => { return a;
    } } };
 println(f(Option.Some((7, 1))), f(Option.Some((7, 2))), f(Option.None));
 let g = fn() -> int { match e { E.B((n, q)) => { return n + q.len + s.len;
    } E.A(n) => { return n;
    } } };
    println(g(), a);
 let sum = 0;
    let ps = [(1, 2), (3, 4)];
    let h = fn() { for (p, q) in ps { sum += p * q;
    } let (a, b) = (10, 20);
    sum += a + b;
    };
    h();
    println(sum, a);
 let u = 1;
    let w = 2;
    let sw = fn() { (u, w) = (w, u);
    };
    sw();
    println(u, w);
    return 0;
    }
"##, r##"107 10 1
9 1
44 1
2 1
"##);
}

#[test]
fn maps_and_fields_own_closures() {
    good("closures_maps_and_fie", r##"
struct Btn { own name: str, on: closure(int) -> int }
fn build(n: int) -> Btn { let own_name = f"b{n}";
    let c = 0;
    return Btn { name: f"B{n}", on: move fn(d: int) -> int { c += d;
    return c + own_name.len;
    } };
    }
fn main() -> int { let m: *Map<str, Btn> = new_map();
    for i in 0..3 { m.insert(f"k{i}", build(i));
    } m.insert("k1", build(9));
    if let Some(b) = m.get("k1") { println(b.on(2), b.on(2), b.name);
    }
 let b = build(4);
    b.on = fn(d: int) -> int => d;
    println(b.on(8));
    b = build(5);
    println(b.on(1));
    return 0;
    }
"##, r##"4 6 B9
8
3
"##);
}

#[test]
fn a_later_operand_must_not_release_an_earlier_one() {
    rejected("closure_operands", r##"fn bad() -> closure() -> int { let t = (f"x{1}", 2); return fn() -> int => t.0.len + t.1; }
fn main() -> int { let f = bad(); println(f()); return 0; }"##, "E0406", &["borrowed from local 't'"]);
    rejected("closure_operands", r##"fn say(s: str, n: int, t: str) { println(s, n, t); }
fn main() -> int { let s = f"a{1}"; let f = fn() -> int { s = f"zz{s}"; return s.len; }; say(s, f(), s); println(s, f(), s); let t = s + f"{f()}"; println(t); return 0; }"##, "E0406", &["before the same expression uses it"]);
    rejected("closure_operands", r##"fn main() -> int { let v: *Vec<str> = new_vec(); v.push(f"a{1}"); let f = fn() -> int { v.clear(); return 1; }; println(v[0], f()); return 0; }"##, "E0406", &["before the same expression uses it"]);
    rejected("closure_operands", r##"enum E { A(str), N }
fn show(e: E, n: int) { println(e, n); }
fn main() -> int { let e = E.A(f"q{1}"); let f = fn() -> int { e = E.N; return 1; }; show(e, f()); return 0; }"##, "E0406", &["before the same expression uses it"]);
    rejected("closure_operands", r##"struct M { own cb: closure(*M, str) -> void; own name: str; }
fn main() -> int { let k = 1; let m = new M { cb: fn(x: *M, s: str) { x.name = f"new{k}"; println(s); }, name: f"n{1}" };  m.cb(m, m.name); return 0; }"##, "E0406", &["'the closure' may release 'm.name'"]);
}
