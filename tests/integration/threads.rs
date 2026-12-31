//! `std/thread`: threads, locks, atomic numbers, channels and parallel loops.
use super::*;
use backend_audit::check_all;
use qed::diagnostics::CompileError;

#[path = "thread_globals.rs"]
mod variables;
#[path = "thread_closures.rs"]
mod closures;
#[path = "thread_values.rs"]
mod values;

const HEAD: &str = r#"
import std.thread { spawn, start, spawn_with, start_with, new_mutex, new_atomic, new_channel, parallel_map, parallel_for, cpu_count, Thread, Mutex, Channel, AtomicInt, Task, Guard };
import std.vec { Vec, new_vec };
import std.map { Map, new_map };
import std.option { Option };
struct Big { own name: str; n: int; }
struct View { of: *Big; }
struct Text { t: str; }
struct Holder { own big: *Big; n: int; }
"#;

fn verify(body: &str, mode: VerifyMode) -> Result<(), CompileError> {
    let dir = TestDir(temp_test_dir("threads"));
    let path = dir.0.join("main.qed");
    fs::write(&path, format!("{HEAD}{body}")).unwrap();
    qed::verify_file(&path, mode, true).map(|_| ())
}

fn rejects(code: &str, bodies: &[&str]) {
    for body in bodies {
        let error = verify(body, VerifyMode::Hybrid).expect_err(body);
        assert_eq!(error.code, code, "{body}\n{error}");
    }
}

fn runs(name: &str, body: &str, expected: &str) {
    check_all(name, &format!("{HEAD}{body}"), expected);
}

#[test]
fn threads_take_and_return_values() {
    runs("thread_values", r#"
fn work(b: *Big) -> *Big { return new Big { name: b.name + "!", n: b.n + 1 }; }
fn length(s: str) -> int { return s.len; }
fn sum(v: *Vec<int>) -> int { let out = 0; for x in v { out += x; } return out; }
fn twice(x: int) -> int { let t = spawn_with(plus, x); return t.join() + x; }
fn plus(x: int) -> int { return x + 1; }
fn quiet(b: *Big) { b.n = 5; }
fn main() {
    let r = spawn_with(work, new Big { name: "x" + "y", n: 1 }).join();
    let v: *Vec<int> = new_vec();
    for i in 0..100 { v.push(i); }
    let a = spawn_with(sum, v);
    let b = spawn_with(length, "ab" + "cd");
    println(r.name, r.n, a.join(), b.join(), spawn_with(twice, 20).join(), cpu_count() > 0);
    let left = start_with(quiet, new Big { name: "a" + "b", n: 1 });
    start_with(quiet, new Big { name: "c" + "d", n: 1 });
}
"#, "xy! 2 4950 4 41 true\n");
}

#[test]
fn many_threads_share_handles() {
    runs("thread_handles", r#"
struct Ctx { own ch: *Channel<*Big>; own m: *Mutex<int>; own hits: *AtomicInt; id: int; }
fn produce(c: *Ctx) {
    for i in 0..500 {
        c.ch.send(new Big { name: f"p{c.id}-{i}", n: i });
        let g = c.m.lock();
        g.value += 1;
        c.hits.add(1);
    }
}
fn find(m: *Mutex<*Vec<int>>, x: int) -> bool {
    for i in 0..5 {
        let g = m.lock();
        if i == 3 { return g.value.len == x; }
        g.value.push(i);
    }
    return false;
}
fn main() {
    let ch: *Channel<*Big> = new_channel(4);
    let m = new_mutex(0);
    let hits = new_atomic(0);
    let ts: *Vec<*Task> = new_vec();
    for id in 0..4 { ts.push(start_with(produce, new Ctx { ch: ch.clone(), m: m.clone(), hits: hits.clone(), id: id })); }
    let sum = 0;
    for i in 0..2000 { match ch.recv() { Some(b) => { sum += b.n; } None => { println("?"); } } }
    while ts.len > 0 { let t = ts.pop(); t.join(); }
    println(sum, hits.load(), m.lock().value);
    println(hits.swap(5), hits.compare_swap(4, 9), hits.compare_swap(5, 9), hits.load());
    let list = new_mutex(new_vec<int>());
    println(find(list, 3), find(list, 0), list.lock().value.len);
}
"#, "499000 2000 2000\n2000 false true 9\ntrue false 6\n");
}

#[test]
fn a_channel_ends_what_nobody_received() {
    runs("thread_channel", r#"
enum Msg { Put(*Big), Note(str), Quit }
fn read(c: *Channel<Msg>) {
    while true {
        match c.recv() {
            Some(m) => { match m { Msg.Put(b) => { println(b.name); } Msg.Note(s) => { println(s); } Msg.Quit => { return; } } }
            None => { return; }
        }
    }
}
fn main() {
    let c: *Channel<Msg> = new_channel(2);
    let t = start_with(read, c.clone());
    c.send(Msg.Put(new Big { name: "a" + "b", n: 1 }));
    c.send(Msg.Note("x" + "y"));
    c.send(Msg.Quit);
    t.join();
    let d: *Channel<str> = new_channel(3);
    println(d.send("k" + "l"), d.send("m" + "n"), d.len());
    d.close();
    println(d.send("o" + "p"));
    match d.recv() { Some(s) => { println(s); } None => {} }
    let e: *Channel<str> = new_channel(3);
    e.send("left" + "over");
    match e.try_recv() { Some(s) => { println(s); } None => {} }
    match e.try_recv() { Some(s) => { println(s); } None => { println("empty"); } }
    e.send("left" + "over");
}
"#, "ab\nxy\ntrue true 2\nfalse\nkl\nleftover\nempty\n");
}

#[test]
fn parallel_loops_only_borrow() {
    runs("thread_loops", r#"
struct S { own a: *AtomicInt; own m: *Mutex<int>; }
fn square(v: int[], i: int) -> int { if i < 0 || i >= v.len { return 0; } return v[i] * v[i]; }
fn name(v: *Vec<str>, i: int) -> str { return f"{v.len}-{i}"; }
fn count(v: *S, i: int) { v.a.add(i); let g = v.m.lock(); g.value += 1; }
fn inner(v: int, i: int) -> int { return v + i; }
fn outer(v: int, i: int) -> int { let r = parallel_map(3, v + i, inner); let sum = 0; for x in r { sum += x; } return sum; }
fn copy(v: *Vec<int>, i: int) -> *Vec<int> { let w: *Vec<int> = new_vec(); for x in v { w.push(x + i); } return w; }
fn main() {
    let v = make int[1000];
    for i in 0..v.len { v[i] = i; }
    let total = 0;
    for x in parallel_map(1000, v, square) { total += x; }
    let words: *Vec<str> = new_vec();
    words.push("a" + "b");
    let names = parallel_map(20, words, name);
    println(total, names.len, parallel_map(0, 1, inner).len);
    if names.len == 20 { println(names[19]); }
    let s = new S { a: new_atomic(0), m: new_mutex(0) };
    parallel_for(100, s, count);
    println(s.a.load(), s.m.lock().value);
    for x in parallel_map(3, 1, outer) { println(x); }
    let base: *Vec<int> = new_vec();
    base.push(7);
    for row in parallel_map(2, base, copy) { println(row.len); }
}
"#, "332833500 20 0\n1-19\n4950 100\n6\n9\n12\n1\n1\n");
}

/// `--safe` decrypts a literal in place at its first use. The end of the text
/// is the last part, so a thread that does not wait reads garbage there.
#[test]
fn threads_share_the_first_use_of_a_literal() {
    let source = r#"
import std.thread { spawn_with, new_atomic, AtomicInt };
fn text() -> str { return "TEXT"; }
fn check(ready: *AtomicInt) -> int {
    ready.add(1);
    while ready.load() < 4 { }
    let s = text();
    let wrong = 0;
    for k in 0..60000 { let i = 59999 - k; if s[i] as int != 97 + i % 10 { wrong += 1; } }
    return wrong;
}
fn main() {
    let ready = new_atomic(0);
    let a = spawn_with(check, ready.clone());
    let b = spawn_with(check, ready.clone());
    let c = spawn_with(check, ready.clone());
    let d = spawn_with(check, ready.clone());
    println(a.join() + b.join() + c.join() + d.join());
}
"#.replace("TEXT", &"abcdefghij".repeat(6000));
    check_all("thread_literal", &source, "0\n");
}

/// Text, structs by value and enums go through every handle once.
#[test]
fn handles_lose_nothing() {
    let source = format!("{HEAD}{}", r#"
struct S { own a: str; n: int; }
struct R { v: str[]; }
enum E { T(str), P(str[]), N(int), V(S) }
fn id(n: int) -> str { return f"r{n}"; }
fn es(s: int, n: int) -> E { if n % 4 == 0 { return E.T(f"r{n}"); } if n % 4 == 1 { return E.N(n); } if n % 4 == 2 { return E.V(S { a: f"s{n}", n: n }); } let v = make str[2]; v[0] = f"v{n}"; return E.P(v); }
fn sv(s: S) -> S { return S { a: s.a + "!", n: s.n }; }
fn show(e: E) { match e { E.T(t) => { println(t); } E.P(p) => { println(p); } E.N(n) => { println(n); } E.V(s) => { println(s.a); } } }
fn rd(s: str, i: int) { println(s, i); }
fn say(s: str) { println(s); }
fn main() {
    let c: *Channel<str> = new_channel(4);
    c.send("a" + "b"); c.send("c" + "d"); c.send("lit");
    match c.recv() { Some(s) => { println(s); } None => {} }
    println(spawn_with(id, 3).join());
    start_with(say, "x" + "y").join();
    let q: *Channel<E> = new_channel(9);
    for i in 0..8 { q.send(es(0, i)); }
    for i in 0..5 { match q.recv() { Some(e) => { show(e); } None => {} } }
    let m = new_mutex("q" + "r"); { let g = m.lock(); g.value = g.value + "z"; }
    println(m.lock().value);
    let me = new_mutex(es(0, 2)); { let g = me.lock(); g.value = es(0, 3); } show(me.lock().value);
    println(spawn_with(sv, S { a: "k" + "l", n: 2 }).join().a);
    let ms = new_mutex(S { a: "k" + "l", n: 2 }); { let g = ms.lock(); g.value.a = "new" + "er"; g.value.n = 4; } println(ms.lock().value.a);
}
"#);
    check_all("thread_leaks", &source, "ab\nr3\nxy\nr0\n1\ns2\n[\"v3\", null]\nr4\nqrz\n[\"v3\", null]\nkl!\nnewer\n");
    let dir = TestDir(temp_test_dir("thread_leaks"));
    fs::write(dir.0.join("main.qed"), &source).unwrap();
    let bin = bin_path(&dir.0, "app");
    qed::compile_to_binary(&dir.0.join("main.qed"), &bin, &BuildOptions::default()).unwrap();
    leaks::assert_no_leaks("thread_leaks", &bin);
}

#[test]
fn whole_lines_and_a_trap() {
    let dir = TestDir(temp_test_dir("thread_lines"));
    fs::write(dir.0.join("main.qed"), format!("{HEAD}{}", r#"
fn say(v: int, i: int) { println("one", i % 10, "line"); }
fn main() { parallel_for(3000, 0, say); }
"#)).unwrap();
    let (code, out) = compile_and_run(&dir.0, "main.qed", BuildOptions::default());
    let whole = |line: &str| line.len() == 10 && line.starts_with("one ") && line.ends_with(" line");
    assert!(code == 0 && out.lines().count() == 3000 && out.lines().all(whole), "{out}");

    fs::write(dir.0.join("trap.qed"), format!("{HEAD}{}", r#"
fn bad(v: int, i: int) { println(1 / (i - 50)); }
fn main() { parallel_for(1000, 0, bad); println("never"); }
"#)).unwrap();
    let (code, out, err) = compile_and_watch(&dir.0, "trap.qed", BuildOptions::default());
    assert!(code == 1 && err.contains("division by zero") && !out.contains("never"), "{code} {out}{err}");
}

#[test]
fn a_waiting_thread_does_not_keep_the_program() {
    let dir = TestDir(temp_test_dir("thread_end"));
    fs::write(dir.0.join("main.qed"), format!("{HEAD}{}", r#"
fn wait(c: *Channel<int>) { c.recv(); }
fn main() { let c: *Channel<int> = new_channel(1); start_with(wait, c.clone()); println("end"); }
"#)).unwrap();
    assert_eq!(compile_and_run(&dir.0, "main.qed", BuildOptions::default()), (0, "end\n".to_string()));
}

#[test]
fn only_owned_values_cross() {
    rejects("E0420", &[
        r#"fn f(v: *View) { println(v.of.n); }
fn main(){ let b = new Big{name:"a"+"b",n:1}; let t=start_with(f,new View{of:b}); t.join(); }"#,
        r#"fn f(v: *Text) { println(v.t); }
fn main(){ let t=start_with(f,new Text{t:"a"}); t.join(); }"#,
        r#"fn f(v: ptr) { }
fn main(){ let t=start_with(f,null); t.join(); }"#,
        r#"fn f(g: *Guard<int>) { g.value = 1; }
fn main(){ let m=new_mutex(1); let t=start_with(f,m.lock()); t.join(); }"#,
        r#"fn main(){ let b = new Big{name:"a"+"b",n:1}; let c: *Channel<*View> = new_channel(1); c.send(new View{of:b}); }"#,
        r#"fn main(){ let b = new Big{name:"a"+"b",n:1}; let c = new_mutex(new View{of:b}); }"#,
        r#"fn main(){ let m = new_mutex(1); let c = m.core; }"#,
        r#"fn f(v: *Vec<View>) { }
fn main(){ let v: *Vec<View> = new_vec(); let t=start_with(f,v); t.join(); }"#,
    ]);
    rejects("E0406", &[
        r#"fn f(v: *Vec<int>) { v.push(1); }
fn main(){ let v: *Vec<int> = new_vec(); let w = v; let t=start_with(f,v); w.push(2); t.join(); }"#,
        r#"fn f(v: *Vec<int>) { v.push(1); }
fn main(){ let v: *Vec<int> = new_vec(); let t=start_with(f,v); v.push(2); t.join(); }"#,
        r#"fn f(v: *Big) { v.n = 1; }
fn main(){ let v: *Vec<*Big> =new_vec(); v.push(new Big{name:"a",n:1}); let t=start_with(f,v[0]); t.join(); }"#,
        r#"fn main(){ let m=new_mutex(new Big{name:"a"+"b",n:1}); let g=m.lock(); let b=g.value; g.unlock(); b.n=2; }"#,
        r#"fn get(m: *Mutex<*Big>) -> *Big { let g=m.lock(); return g.value; }
fn main(){ let m=new_mutex(new Big{name:"a"+"b",n:1}); println(get(m).n); }"#,
        r#"fn f(v: int) {}
fn main(){ let t=start_with(f,1); t.join(); t.join(); }"#,
        r#"fn f(v: *Big) { v.n = 1; }
fn main(){ let b=new Big{name:"a",n:1}; let p=b as ptr; let t=start_with(f,p as *Big); b.n=3; t.join(); }"#,
        r#"fn f(v: *Big) { v.n = 1; }
fn go(x: *View) { let t=start_with(f,x.of); }
fn main(){ let b=new Big{name:"a",n:1}; let w = new View{of:b}; go(w); b.n=3; println(b.n); }"#,
        r#"fn f(v: *Big) { v.n = 1; }
fn main(){ let b=new Big{name:"a",n:1}; let w = new View{of:b}; let t=start_with(f,w.of); b.n=3; println(b.n); }"#,
        r#"fn f(v: *Big) { v.n = 1; }
fn get(x: *View) -> *Big { return x.of; }
fn main(){ let b=new Big{name:"a",n:1}; let w = new View{of:b}; let t=start_with(f,get(w)); b.n=3; println(b.n); }"#,
        r#"fn go(x: *View, c: *Channel<*Big>) { c.send(x.of); }
fn main(){ let b=new Big{name:"a",n:1}; let w = new View{of:b}; let c: *Channel<*Big> = new_channel(1); go(w,c); b.n=3; println(b.n); }"#,
    ]);
}

#[test]
fn threads_stay_away_from_module_variables() {
    rejects("E0421", &[
        r#"let n = 0;
fn f(v: int) { n += v; }
fn main(){ let t=start_with(f,1); t.join(); println(n); }"#,
        r#"let n = 0;
fn g() -> int { return n; }
fn f(v: int) -> int { return g()+v; }
fn main(){ let t=spawn_with(f,1); println(t.join()); }"#,
        r#"let n = 0;
fn g() -> int { return n; }
struct S { f: fn() -> int; }
fn f(v: *S) -> int { let h = v.f; return h(); }
fn main(){ let t=spawn_with(f,new S{f:g}); println(t.join()); }"#,
        r#"let n = 0;
fn f(v: int, i: int) { n += i; }
fn main(){ parallel_for(10,0,f); println(n); }"#,
        r#"let n = 0;
fn f(v: int) { n += v; }
fn go(h: fn(int) -> void) { let t=start_with(h,1); t.join(); }
fn main(){ go(f); println(n); }"#,
    ]);
    verify("const N = 5;\nconst T = [1, 2, 3];\nfn f(v: int) -> int { return N + T.len + v; }\nfn main() { println(spawn_with(f, 1).join()); }", VerifyMode::Strict).unwrap();
}

#[test]
fn parallel_loops_cannot_change_what_they_share() {
    rejects("E0422", &[
        r#"fn f(v: *Holder, i: int) { let b = v.big; let c = b; c.n = i; }
fn main(){ let v=new Holder{big:new Big{name:"a",n:1},n:1}; parallel_for(10,v,f); }"#,
        r#"fn f(v: *Big, i: int) { v.n += i; }
fn main(){ let v=new Big{name:"a",n:1}; parallel_for(10,v,f); }"#,
        r#"fn id(b: *Big) -> *Big { return b; }
fn f(v: *Holder, i: int) { let b = id(v.big); b.n = i; }
fn main(){ let v=new Holder{big:new Big{name:"a",n:1},n:1}; parallel_for(10,v,f); }"#,
        r#"struct TS { own ts: *Vec<*Task>; }
fn f(v: *TS, i: int) { let t = v.ts.pop(); t.join(); }
fn main(){ let v=new TS{ts:new_vec()}; parallel_for(1,v,f); }"#,
        r#"fn f(v: *Holder, i: int) { let b = new Big{name:"q",n:1}; for k in 0..2 { b.n = k; let c = b; if k == 0 { c = v.big; } c.n = 3; } }
fn main(){ let v=new Holder{big:new Big{name:"a",n:1},n:1}; parallel_for(10,v,f); }"#,
        r#"fn f(v: *Map<int,int>, i: int) { v[i] = i; }
fn main(){ let v: *Map<int,int> =new_map(); parallel_for(10,v,f); }"#,
        r#"fn f(v: *Vec<*Big>, i: int) -> *Big { return v[i]; }
fn main(){ let v: *Vec<*Big> =new_vec(); v.push(new Big{name:"a",n:1}); let r = parallel_map(1,v,f); println(r[0].n); }"#,
        r#"fn f(v: *Vec<str>, i: int) -> str { return v[i]; }
fn main(){ let v: *Vec<str> =new_vec(); v.push("a"+"b"); let r = parallel_map(1,v,f); println(r[0]); }"#,
        r#"fn f(v: *Big, i: int) { v.name = f"{i}"; }
fn main(){ let v=new Big{name:"a",n:1}; parallel_for(10,v,f); }"#,
        r#"fn f(v: *Holder, i: int) { let o: Option<*Big> = Option.Some(v.big); match o { Some(b) => { b.n = i; } None => {} } }
fn main(){ let v=new Holder{big:new Big{name:"a",n:1},n:1}; parallel_for(10,v,f); }"#,
        r#"fn f(v: *Vec<int>, i: int) { v.push(i); }
fn main(){ let v: *Vec<int> =new_vec(); parallel_for(10,v,f); }"#,
        r#"fn f(v: int[], i: int) { v[0] += i; }
fn main(){ let v=make int[3]; parallel_for(10,v,f); }"#,
        r#"fn f(v: *Holder) -> *Big { return v.big; }
fn main(){ let t=spawn_with(f,new Holder{big:new Big{name:"a",n:1},n:1}); println(t.join().n); }"#,
        r#"fn f(v: *Holder) -> str { return v.big.name; }
fn main(){ let t=spawn_with(f,new Holder{big:new Big{name:"a"+"q",n:1},n:1}); println(t.join()); }"#,
    ]);
}

#[test]
fn a_struct_by_value_inside_of_shared_memory_is_shared() {
    let head = "struct Q { a: int; b: int; }\nimpl Q { fn set(self) { self.a = 4; } fn sum(self) -> int { return self.a + self.b; } }\nstruct O { q: Q; own s: *Vec<Q>; }\nfn make_o() -> *O { return new O { q: Q { a: 1, b: 2 }, s: new_vec() }; }\n";
    for body in [
        "fn f(v: Q[], i: int) { if v.len > 0 { v[0].b = i; } }\nfn main() { parallel_for(2, make Q[4], f); }",
        "fn f(v: *O, i: int) { v.q.a = i; }\nfn main() { parallel_for(2, make_o(), f); }",
        "fn f(v: *O, i: int) { v.q.set(); }\nfn main() { parallel_for(2, make_o(), f); }",
        "fn f(v: *O, i: int) { if v.s.len > 0 { v.s[0].b = 3; } }\nfn main() { parallel_for(2, make_o(), f); }",
    ] {
        rejects("E0422", &[&format!("{head}{body}")]);
    }
    let copies = "fn f(v: *O, i: int) -> int { let q = v.q; q.a = i; q.set(); return q.a + v.q.sum(); }\nfn main() { println(parallel_map(2, make_o(), f)[0]); }";
    verify(&format!("{head}{copies}"), VerifyMode::Hybrid).unwrap();
}

#[test]
fn nothing_is_known_about_what_others_can_change() {
    let unknown = [
        r#"fn main(){ let a=new_atomic(1); prove(a.load()==a.load()); }"#,
        r#"fn main(){ let a=new_atomic(1); a.store(4); let x=a.load(); prove(x==4); }"#,
        r#"fn main(){ let m=new_mutex(1); let g=m.lock(); g.value=4; g.unlock(); let h=m.lock(); prove(h.value==4); }"#,
        r#"fn f(m: *Mutex<*P>) { let g=m.lock(); g.value.n=4; g.unlock(); let h=m.lock(); prove(h.value.n==4); }
fn main(){ f(new_mutex(new P { n: 1})); }"#,
        r#"fn main(){ let c: *Channel<int> = new_channel(3); c.send(1); let l=c.len(); prove(l==1); }"#,
        r#"fn main(){ let c: *Channel<int> = new_channel(3); let l=c.len(); let k=c.len(); prove(l==k); }"#,
        r#"fn main(){ let m=new_mutex(5); let g=m.lock(); prove(g.value==5); }"#,
        r#"fn main(){ let a=new_atomic(1); let x=a.add(1); prove(x==2); }"#,
        r#"fn main(){ let a=new_atomic(1); let b=a.compare_swap(1,2); let c=a.compare_swap(1,2); prove(b==c); }"#,
        r#"fn main(){ let m=new_mutex(new P { n: 3}); let i=0; while i<2 { let g=m.lock(); if i==0 { g.value.n=9; } else { prove(g.value.n==9); } i+=1; } }"#,
    ];
    for body in unknown {
        let error = verify(&format!("struct P {{ n: int; }}\n{body}"), VerifyMode::Strict).expect_err(body);
        assert_eq!(error.code, "E0400", "{body}\n{error}");
    }
    verify("fn main() { let m = new_mutex(1); let g = m.lock(); g.value = 4; prove(g.value == 4); }", VerifyMode::Strict).unwrap();
    rejects("E0402", &["fn main() { let c: *Channel<int> = new_channel(0); }"]);
}

/// The arrow in `start_with<(View, fn(int) -> int)>` is no closing bracket. The call
/// was not recognized, and nothing was checked.
#[test]
fn function_types_in_type_arguments_hide_no_call() {
    let id = "fn id(n: int) -> int { return n; }\n";
    let main = "fn main() { let b = new Big { name: \"a\", n: 1 };";
    let start = format!("{id}fn f(t: (View, fn(int) -> int)) {{ t.0.of.n = 1; }}\n{main} let t = start_with(f, (View {{ of: b }}, id)); b.n = 2; t.join(); }}");
    let send = format!("{id}{main} let c: *Channel<(View, fn(int) -> int)> = new_channel(1); c.send((View {{ of: b }}, id)); b.n = 2; }}");
    let guard = format!("{id}{main} let m = new_mutex((View {{ of: b }}, id)); b.n = 2; println(m.lock().value.1(3)); }}");
    rejects("E0420", &[&start, &send, &guard]);
    let shared = format!("{id}fn f(t: (*Big, fn(int) -> int), i: int) {{ t.0.n = i; }}\n{main} parallel_for(9, (b, id), f); }}");
    rejects("E0422", &[&shared]);
}

/// A guard without a name ends with its statement, unless something still
/// points into the value.
#[test]
fn unnamed_guards_end_with_their_statement() {
    runs("thread_unnamed_guard", r#"
fn get(m: *Mutex<int>) -> int { return m.lock().value; }
fn main() {
    let m = new_mutex(1);
    let x = m.lock().value;
    m.lock().value += x;
    if m.lock().value == 2 { m.lock().value = 5; }
    while m.lock().value < 9 { m.lock().value += 1; }
    m.lock();
    let y = m.lock().value;
    println(y, get(m) + get(m));
    let s = new_mutex("a" + "b");
    let text = s.lock().value.clone();
    println(text, s.lock().value.len);
}
"#, "9 18\nab 2\n");
}

/// The first lock of a thread asks who holds the lock and who the thread is.
/// macOS may answer the second with the value of a thread that has just ended.
#[test]
fn a_new_thread_is_not_taken_for_one_that_ended() {
    runs("thread_identity", r#"
struct Sum { n: int; done: int; }
struct Job { own sum: *Mutex<*Sum>; }
fn main() {
    // A few more items than threads: some threads end while others start.
    let items = cpu_count() + cpu_count() / 3 + 1;
    let ok = true;
    for round in 0..1000 {
        let job = new Job { sum: new_mutex(new Sum { n: 0, done: 0 }) };
        parallel_for(items, job, fn(j: *Job, i: int) {
            let g = j.sum.lock();
            for k in 0..300 { g.value.n += (k ^ i) % 3; }
            g.value.done += 1;
        });
        if job.sum.lock().value.done != items { ok = false; }
    }
    println(ok);
}
"#, "true\n");
}
