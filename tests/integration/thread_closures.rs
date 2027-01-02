//! Closures in threads: they cross only if nobody else can reach what they hold.
use super::*;

const COUNTER: &str = "let n = 0; let c = fn() { n += 1; };";
const OWN_COUNTER: &str = "let n = 0; let c = move fn() { n += 1; };";
const BIG: &str = "let b = new Big { name: \"a\" + \"b\", n: 1 };";

#[test]
fn closures_run_in_threads() {
    runs("thread_closures", r#"
fn hello() { println("hello"); }
fn later<T>(own x: T) -> *Thread<T> { return spawn(move fn() -> T { return x.clone(); }); }
fn main() {
    let m = new_mutex(0);
    let tasks: *Vec<*Task> = new_vec();
    for i in 0..4 {
        let mine = m.clone();
        tasks.push(start(move fn() { for k in 0..100 { mine.lock().value += i; } }));
    }
    while tasks.len > 0 { tasks.pop().join(); }
    println(m.lock().value);

    let b = new Big { name: "in" + "ner", n: 5 };
    let next = move fn() -> int { b.n += 1; return b.n; };
    println(spawn(move fn() -> int { return next() + next(); }).join());

    let text = "a" + "b";
    println(later(text).join(), spawn(move fn() -> str { return "new" + "!"; }).join());
    start(hello).join();
    start(move fn() { println("left"); }).join();

    let limit = 10;
    let list = [1, 2, 3];
    let r = parallel_map(3, 0, fn(s: int, i: int) -> int { return if 0 <= i && i < list.len { list[i] * limit } else { 0 }; });
    let hits = new_atomic(0);
    parallel_for(50, 1, fn(s: int, i: int) { hits.add(s); });
    println(r.len, list.len, hits.load());
}
"#, "600\n13\nab new!\nhello\nleft\n3 3 50\n");
}

#[test]
fn closures_go_through_channels() {
    runs("thread_closure_channel", r#"
fn main() {
    let jobs: *Channel<closure() -> int> = new_channel(4);
    let work = jobs.clone();
    let t = spawn(move fn() -> int {
        let sum = 0;
        while true {
            match work.recv() { Some(job) => { sum += job(); sum += job(); } None => { return sum; } }
        }
        return sum;
    });
    for i in 0..3 {
        let calls = i * 10;
        jobs.send(move fn() -> int { calls += 1; return calls; });
    }
    jobs.close();
    println(t.join());
}
"#, "69\n");
}

/// The thread that made these closures can still reach what they hold.
#[test]
fn closures_with_shared_captures_do_not_cross() {
    let bodies = [
        format!("fn main() {{ let n = 0; let t = start(fn() {{ n += 1; }}); n += 1; t.join(); }}"),
        format!("fn main() {{ {BIG} let t = start(fn() {{ b.n = 2; }}); b.n = 3; t.join(); }}"),
        format!("struct V {{ b: *Big; }}\nfn main() {{ {BIG} let v = V {{ b: b }}; let t = start(move fn() {{ v.b.n = 2; }}); b.n = 3; t.join(); }}"),
        format!("fn main() {{ {BIG} let p = b as ptr; let t = start(move fn() {{ println(p == null); }}); b.n = 3; t.join(); }}"),
        "fn main() { let m = new_mutex(1); let g = m.lock(); let t = start(move fn() { g.unlock(); }); t.join(); }".to_string(),
        // `move` does not help if a captured closure shares something.
        format!("fn main() {{ {COUNTER} let t = start(move fn() {{ c(); }}); n += 1; t.join(); }}"),
        format!("struct S {{ own f: closure() -> void; }}\nfn main() {{ {COUNTER} let s = new S {{ f: c }}; let t = start_with(fn(s: *S) {{ s.f(); }}, s); n += 1; t.join(); }}"),
        "fn main() { let n = 0; let v: *Vec<closure() -> void> = new_vec(); v.push(fn() { n += 1; }); let t = start(move fn() { println(v.len); }); n += 1; t.join(); }".to_string(),
        "fn main() { let n = 0; let v: Option<closure() -> void> = Option.Some(fn() { n += 1; }); let t = start(move fn() { match v { Some(f) => { f(); } None => {} } }); n += 1; t.join(); }".to_string(),
        format!("fn main() {{ {COUNTER} let ch: *Channel<closure() -> void> = new_channel(1); ch.send(c); n += 1; }}"),
        format!("fn main() {{ {COUNTER} let m = new_mutex(c); let t = start(move fn() {{ m.lock().value(); }}); n += 1; t.join(); }}"),
        // Any closure of this type may arrive here.
        "fn run(f: closure() -> void) { let t = start(f); t.join(); }\nfn main() { let n = 0; run(fn() { n += 1; }); println(n); }".to_string(),
        "fn main() { let t = spawn(move fn() -> closure() -> int { let k = 1; let h = fn() -> int { k += 1; return k; }; return h; }); println(t.join()()); }".to_string(),
    ];
    rejects("E0420", &bodies.each_ref().map(String::as_str));
}

#[test]
fn parallel_closures_only_read_what_they_hold() {
    let bodies = [
        "fn main() { let n = 0; parallel_for(9, 0, fn(s: int, i: int) { n += i; }); println(n); }".to_string(),
        "fn main() { let n = 5; let r = parallel_map(3, 0, move fn(s: int, i: int) -> int { n += 1; return n; }); println(r.len); }".to_string(),
        format!("fn main() {{ {BIG} parallel_for(9, 0, fn(s: int, i: int) {{ b.n = i; }}); println(b.n); }}"),
        // Calling a closure that counts changes it.
        format!("fn main() {{ {OWN_COUNTER} parallel_for(9, 0, fn(s: int, i: int) {{ c(); }}); }}"),
        format!("fn main() {{ {OWN_COUNTER} parallel_for(9, 0, move fn(s: int, i: int) {{ c(); }}); }}"),
        format!("fn main() {{ {OWN_COUNTER} parallel_for(9, c, fn(f: closure() -> void, i: int) {{ f(); }}); }}"),
        "fn go(f: closure(int, int) -> void) { parallel_for(9, 1, f); }\nfn main() { let n = 0; go(fn(s: int, i: int) { n += i; }); println(n); }".to_string(),
        // The capture ends with the thread.
        format!("fn main() {{ {BIG} println(spawn(move fn() -> str {{ return b.name; }}).join()); }}"),
        format!("fn main() {{ {BIG} println(spawn(move fn() -> *Big {{ return b; }}).join().n); }}"),
    ];
    rejects("E0422", &bodies.each_ref().map(String::as_str));
}

#[test]
fn closures_give_away_what_they_take() {
    let used = format!("fn main() {{ {BIG} let t = start(move fn() {{ println(b.n); }}); println(b.n); t.join(); }}");
    rejects("E0406", &[&used]);
}

/// The function behind the closure is only known as a value.
#[test]
fn functions_turned_into_closures_stay_away_from_variables() {
    let head = "let g = 0;\nfn bump() { g += 1; }\nfn main() { run(bump); }\nfn run(f: fn() -> void) {";
    let direct = format!("{head} let c: closure() -> void = f; let t = start(c); g += 1; t.join(); }}");
    let inside = format!("{head} let t = start(move fn() {{ f(); }}); g += 1; t.join(); }}");
    rejects("E0421", &[&direct, &inside]);
}
