//! Closures next to tuples, and closures that write while the operands of one
//! expression are read.
use super::super::memory_audit::rejected;
use super::super::prover_audit::traps;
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

#[test]
fn closures_change_variables_between_operands_that_need_statements() {
    good("closures_w1", r##"
struct P { a: int, b: int }
fn ok(n: int) -> Result<int, str> { return Result.Ok(n);
    }
fn two(a: int, b: int, c: int) { println(a, b, c);
    }
fn pp(p: P, n: int) { println(p, n);
    }
fn go() -> Result<int, str> { let x = 1;
    let f = fn() -> int { x += 10;
    return x;
    };
    two(x, ok(f())?, x);
    let y = x + ok(f())?;
    println(y);
 two(x, if x > 0 { f() } else { 0 }, x);
    let p = P { a: 1, b: 2 };
    let g = fn() -> Result<int, str> { p.a += 5;
    return Result.Ok(p.a);
    };
    pp(p, g()?);
    println(p.a, g()?, p.a);
    let q = p;
    println(q.a + g()? * 2, q);
    
 let b = x > 0 && ok(f())? > 40 && x > 50;
    println(b, x);
    return Result.Ok(x);
    }
fn main() -> int { println(go());
    return 0;
    }
"##, r##"1 11 11
32
21 31 31
P { a: 1, b: 2 } 6
6 11 11
43 P { a: 11, b: 2 }
false 41
Ok(41)
"##);
}

#[test]
fn closures_with_small_numbers() {
    good("closures_w19", r##"
struct V { x: f32, y: f32, id: i16 }
fn mk(a: i32, b: f32, c: u16) -> closure(i32) -> f32 { return fn(x: i32) -> f32 => (x + a) as f32 * b + c as f32;
    }
fn main() -> int { let a: i32 = 7;
    let b: f32 = 1.5;
    let c: i8 = -3;
    let u: u16 = 65535;
    let f = mk(a, b, u);
    println(f(1));
 let g = fn(x: i32) -> i32 { a += x;
    c += 1;
    b *= 2.0;
    return a;
    };
    println(g(3), g(4));
    println(a, b, c);
 let v = V { x: 1.5, y: 2.5, id: 9 };
    let h = fn() -> f32 => v.x * v.y;
    println(h());
    let m = move fn(d: f32) -> V { v.x += d;
    v.id += 1;
    return v;
    };
    println(m(1.0), m(1.0));
 let t: (i32, f32, u8) = (1, 0.5, 200);
    let q = fn() { t.0 += 1;
    t.1 *= 3.0;
    t.2 -= 100;
    };
    q();
    println(t);
    let w = move fn() -> i32 => t.0;
    println(w());
 let xs: i32[] = [3, 1, 2];
    println(xs.map(fn(x: i32) -> f32 => x as f32 * b));
    xs.sort_by_key(fn(x: i32) -> i32 => -x);
    println(xs, xs.fold(0 as i32, fn(s: i32, x: i32) -> i32 => s + x + a));
    return 0;
    }
"##, r##"65547
10 14
14 6 -1
3.75
V { x: 2.5, y: 2.5, id: 10 } V { x: 3.5, y: 2.5, id: 11 }
(2, 1.5, 100)
2
[18, 6, 12]
[3, 2, 1] 48
"##);
}

#[test]
fn module_variables_hold_closures() {
    good("closures_w16", r##"
let hooks: *Vec<closure(int) -> int> = new_vec();
let last: Option<closure() -> str> = Option.None;
fn on(own f: closure(int) -> int) { hooks.push(f);
    }
fn fire(x: int) -> int { let s = 0;
    for h in hooks { s += h(x);
    } return s;
    }
fn main() -> int { let k = 4;
    let n = 0;
    on(fn(x: int) -> int => x * k);
    let t = f"abcd{1}";
    on(move fn(x: int) -> int => t.len);
 println(fire(2), fire(3), n);
    last = Option.Some(fn() -> str => f"k{k}");
    if let Some(f) = last { println(f());
    } hooks.clear();
    println(fire(1));
    return 0;
    }
"##, r##"13 17 0
k4
0
"##);
}

#[test]
fn a_module_variable_can_be_a_closure() {
    good("closures_w11", r##"
let cb: closure(int) -> int = fn(x: int) -> int => x;
fn main() -> int { let s = f"abc{1}";
    println(cb(1));
    cb = move fn(x: int) -> int => x + s.len;
    println(cb(1));
    return 0;
    }
"##, r##"1
5
"##);
}

#[test]
fn closures_change_the_memory_of_a_module() {
    good("closures_w7", r##"
let names: *Vec<str> = new_vec();
fn add() { names.push(f"n{names.len}");
    }
fn run(f: closure() -> void) { f();
    f();
    }
fn main() -> int { let k = 1;
    let f = fn() { names.push(f"z{k}");
    };
    f();
    run(f);
    println(names.len, names[0]);
    run(fn() { names.clear();
    });
    println(names.len);
    let g: closure() -> void = f;
    g();
    println(names);
    return 0;
    }
"##, r##"3 z1
0
["z1"]
"##);
}

#[test]
fn closures_and_module_variables_keep_borrows_safe() {
    for (text, source) in [
        ("may release this part of", r##"fn take(own s: str, n: int) { println(s, n); }
fn ok(n: int) -> Result<int, str> { return Result.Ok(n); }
fn go() -> Result<int, str> { let s = f"a{1}"; let f = fn() -> int { s = f"zz{s}"; return s.len; }; take(s, ok(f())?); return Result.Ok(1); }
fn main() -> int { println(go()); return 0; }"##),
        ("may release this part of a variable of a module", r##"let names: *Vec<str> = null;
fn clr() { names.clear(); }
fn main() -> int { names = new_vec(); names.push(f"a{1}"); let k = 1; let f = fn() { names.clear(); println(k); }; let r = names[0]; f(); println(r); return 0; }"##),
        ("'show' may release", r##"let names: *Vec<str> = new_vec();
fn show(s: str, f: closure() -> void) { f(); println(s); }
fn main() -> int { names.push(f"a{1}"); let k = 1; show(names[0], fn() { names.clear(); println(k); }); return 0; }"##),
        ("may release 'names'", r##"let names: *Vec<str> = new_vec();
fn main() -> int { names.push(f"a{1}"); names.push(f"b{1}"); let k = 1; names.each(fn(s: str) { names.clear(); println(s, k); }); return 0; }"##),
        ("borrowed from 's'", r##"let cb: closure(int) -> int = fn(x: int) -> int => x;
fn set() { let s = f"abc{1}"; cb = fn(x: int) -> int => x + s.len; }
fn main() -> int { set(); println(cb(1)); return 0; }"##),
        ("'the closure' may release 'cb'", r##"let cb: closure() -> void = fn() { println("one"); };
fn main() -> int { let s = f"abc{1}"; cb = move fn() { println(s); cb = fn() { println("two"); }; println(s); }; cb(); cb(); return 0; }"##),
        ("cannot be a value", r##"let names: *Vec<str> = new_vec();
fn main() -> int { let f = move fn() { names.clear(); }; let hs: *Vec<closure() -> void> = new_vec(); hs.push(f); names.push(f"a{1}"); let r = names[0]; hs[0](); println(r); return 0; }"##),
    ] {
        rejected("closure_globals", source, "E0406", &[text]);
    }
}

#[test]
fn a_closure_call_counts_as_a_write_to_a_module_variable() {
    for source in [
        r##"let total = 0;
fn run(f: closure() -> void) { f(); }
fn main() -> int { let k = 2; run(fn() { total += k; }); prove(total == 0); return 0; }"##,
        r##"let cb: closure() -> void = fn() { };
let n = 0;
fn main() -> int { let k = 2; cb = fn() { n += k; }; cb(); prove(n == 0); return 0; }"##,
    ] {
        traps("closure_globals", source, "");
    }
}
