//! `attempt` of `std/thread`: a failure ends only some work, and nobody sees
//! what it left half done.
use super::backend_audit::{check_all, modes};
use super::prover_audit::verify;
use super::*;

const HEAD: &str = r#"
import std.thread { attempt, start, spawn, new_mutex, new_channel, new_atomic, parallel_for, parallel_map, Channel, Mutex, Guard };
import std.option { Option };
import std.result { Result };
import std.vec { Vec, new_vec }; import std.time;
struct Row { own name: str; n: int; }
fn none() -> Option<int> { return Option.None; }
fn show(r: Result<int, str>) { match r { Ok(v) => { println("ok", v); } Err(e) => { println("failed:", e); } } }
"#;

/// What the program prints. The messages of the checks are on stderr, and some
/// are worded for the build.
fn says(name: &str, body: &str, expected: &str) {
    let dir = TestDir(temp_test_dir(name));
    let entry = dir.0.join("main.qed");
    fs::write(&entry, format!("{HEAD}{body}")).unwrap();
    for (mode, opts) in modes() {
        let (code, text) = compile_and_run(&dir.0, "main.qed", opts);
        assert_eq!((code, text.trim()), (0, expected.trim()), "{name}, {mode}");
    }
}

fn rejects(code: &str, body: &str) {
    match verify(&format!("{HEAD}{body}"), VerifyMode::Hybrid) {
        Ok(_) => panic!("accepted:\n{body}"),
        Err(error) => assert_eq!(error.code, code, "{body}\n{error}"),
    }
}

#[test]
fn every_kind_of_failure_is_contained() {
    says("attempt_kinds", r#"
fn deep(n: int) -> int { if n == 0 { panic("deep"); } return deep(n - 1) + 1; }
fn half(n: int) -> int requires n % 2 == 0 { return n / 2; }
fn failed(r: Result<int, str>) -> bool { return r.is_err(); }
fn main() {
    let (zero, far, big) = (new_atomic(0).load(), new_atomic(9).load(), new_atomic(9223372036854775807).load());
    show(attempt(move fn() -> int { return far * 2; }));
    show(attempt(move fn() -> int { return 1 / zero; }));
    show(attempt(move fn() -> int { return 1 % zero; }));
    println(failed(attempt(move fn() -> int { let a = [1, 2, 3]; return a[far]; })));
    println(failed(attempt(move fn() -> int { let v: *Vec<int> = new_vec(); for i in 0..far { v.push(i); } return v[far]; })));
    println(failed(attempt(move fn() -> int { return half(far); })));
    println(failed(attempt(move fn() -> int { assert(far == 8, "eight"); return 1; })));
    println(failed(attempt(move fn() -> int { let s = "abc"; return s[far] as int; })));
    show(attempt(fn() -> int { return none().unwrap(); }));
    show(attempt(fn() -> int { return deep(2000); }));
    println("end");
}
"#, "ok 18\nfailed: division by zero\nfailed: division by zero\ntrue\ntrue\ntrue\ntrue\ntrue\nfailed: panic\nfailed: panic\nend");
}

#[test]
fn values_come_back_whole() {
    check_all("attempt_values", &format!(r#"{HEAD}
fn main() {{
    let row = new Row {{ name: "a" + "b", n: 4 }};
    match attempt(move fn() -> *Row {{ return new Row {{ name: row.name + "!", n: row.n + 1 }}; }}) {{
        Ok(r) => {{ println(r.name, r.n); }}
        Err(e) => {{ println(e); }}
    }}
    match attempt(fn() -> str {{ return "x" + "y"; }}) {{ Ok(s) => {{ println(s); }} Err(e) => {{ println(e); }} }}
    let r = attempt(fn() -> (int, float, bool) {{ return (1, 2.5, true); }});
    match r {{ Ok(t) => {{ println(t.0, t.1, t.2); }} Err(e) => {{ println(e); }} }}
    show(attempt(fn() -> int {{
        show(attempt(fn() -> int {{ return 3; }}));
        return attempt(fn() -> int {{ return 4; }}).unwrap() + 1;
    }}));
}}
"#), "ab! 5\nxy\n1 2.5 true\nok 3\nok 5\n");
}

/// What a server does: a worker lives long and fails often.
#[test]
fn a_thread_may_fail_many_times() {
    says("attempt_worker", r#"
fn main() {
    let jobs = new_channel<int>(4);
    let results = new_channel<int>(4);
    let (from, to) = (jobs.clone(), results.clone());
    let worker = start(move fn() {
        let go = true;
        while go {
            let (jobs, out) = (from.clone(), to.clone());
            let r = attempt(move fn() -> bool {
                while true {
                    match jobs.recv() {
                        Some(n) => {
                            let text = f"job {n}";
                            if n % 3 == 0 { panic("three"); }
                            out.send(n + text.len);
                        }
                        None => { return true; }
                    }
                }
                return true;
            });
            match r { Ok(done) => { go = false; } Err(e) => { to.send(0 - 1); } }
        }
    });
    let (sum, lost) = (0, 0);
    for i in 0..600 {
        jobs.send(i);
        match results.recv() { Some(n) => { if n < 0 { lost += 1; } else { sum += n; } } None => {} }
    }
    println(sum, lost, results.try_recv().is_none(), jobs.len());
    jobs.close();
    worker.join();
    println("end");
}
"#, "122728 200 true 0\nend");
}

#[test]
fn a_mutex_tells_that_its_holder_failed() {
    says("attempt_poison", r#"
fn main() {
    let rows = new_mutex(new Row { name: "a" + "b", n: 1 });
    let other = new_mutex(5);
    let (r, o) = (rows.clone(), other.clone());
    show(attempt(move fn() -> int {
        o.lock().value += 1;
        let g = r.lock();
        g.value.name = "half";
        return none().unwrap();
    }));
    println(rows.is_poisoned(), other.is_poisoned(), other.lock().value);
    let r2 = rows.clone();
    println(attempt(move fn() -> int { return r2.lock().value.n; }).is_err());
    // It stays so, also for other threads, until someone puts a value in.
    let r3 = rows.clone();
    println(spawn(move fn() -> bool { return r3.is_poisoned(); }).join());
    rows.reset(new Row { name: "new" + "!", n: 2 });
    println(rows.is_poisoned(), rows.lock().value.name);
    rows.reset(new Row { name: "newer" + "!", n: 3 });
    println(rows.lock().value.name);
    for i in 0..50 {
        let m = rows.clone();
        println_if(attempt(move fn() -> int { let g = m.lock(); g.value.n += 1; if i % 2 == 0 { return none().unwrap(); } return g.value.n; }).is_err() != (i % 2 == 0), i);
        if rows.is_poisoned() { rows.reset(new Row { name: f"row {i}", n: i }); }
    }
    println(rows.lock().value.name);
}
fn println_if(wrong: bool, i: int) { if wrong { println("wrong", i); } }
"#, "failed: panic\ntrue false 6\ntrue\ntrue\nfalse new!\nnewer!\nrow 48");
}

/// Without `attempt` around it, a poisoned Mutex ends the program.
#[test]
fn a_poisoned_lock_does_not_open_quietly() {
    let dir = TestDir(temp_test_dir("attempt_fatal"));
    fs::write(dir.0.join("main.qed"), format!(r#"{HEAD}
fn main() {{
    let m = new_mutex(1);
    let n = m.clone();
    show(attempt(move fn() -> int {{ let g = n.lock(); g.value = 2; return none().unwrap(); }}));
    println(m.lock().value);
}}
"#)).unwrap();
    for (mode, opts) in modes() {
        let (code, text, err) = compile_and_watch(&dir.0, "main.qed", opts);
        let end = "RUNTIME CONTRACT VIOLATION: the work that held this Mutex failed, so its value may be half changed (main.qed:14)\n";
        assert_eq!((code, text.as_str()), (1, "failed: panic\n"), "{mode}");
        assert!(err.starts_with("PANIC (") && err.lines().count() == 2 && err.ends_with(end), "{mode}: {err}");
    }
}

#[test]
fn a_parallel_loop_fails_as_a_whole() {
    says("attempt_loop", r#"
fn main() {
    for round in 0..20 {
        let r = attempt(fn() -> int {
            let d = [4, 2, 1, 0];
            let out = parallel_map(1000, d, fn(d: int[], i: int) -> int { return 100 / d[i % 4]; });
            return out.len;
        });
        match r { Ok(n) => { println("wrong", n); } Err(e) => { if e != "division by zero" { println(e); } } }
    }
    let m = new_mutex(0);
    let n = m.clone();
    println(attempt(move fn() -> int {
        parallel_for(1000, n, fn(n: *Mutex<int>, i: int) { let g = n.lock(); g.value += 1; if g.value == 500 { panic("half"); } });
        return 1;
    }).is_err(), m.is_poisoned());
    show(attempt(fn() -> int {
        let d = [4, 2, 1];
        let out = parallel_map(3000, d, fn(d: int[], i: int) -> int {
            match attempt(move fn() -> int { if i % 100 == 0 { panic("some"); } return 1; }) { Ok(n) => { return n; } Err(e) => { return 0; } }
        });
        let sum = 0;
        for x in out { sum += x; }
        return sum;
    }));
}
"#, "true true\nok 2970");
}

/// The end of another thread may make a deadlock. It fails work that waits, not
/// the thread that ends.
#[test]
fn the_last_helper_may_end_late() {
    says("attempt_late", r#"
fn main() {
    let c = new_channel<int>(1);
    let d = c.clone();
    start(move fn() { time.sleep_ms(60); });
    show(attempt(move fn() -> int { return d.recv().unwrap_or(0); }));
    let d2 = c.clone();
    start(move fn() { time.sleep_ms(60); });
    show(attempt(move fn() -> int {
        let e = d2.clone();
        let t = spawn(move fn() -> int { return e.recv().unwrap_or(0); });
        return t.join();
    }));
    c.send(7); // ends the thread of the work above
    let full = new_channel<int>(1);
    full.send(1);
    let d3 = full.clone();
    start(move fn() { time.sleep_ms(60); });
    show(attempt(move fn() -> int { d3.send(2); return 0; }));
    println(full.recv().unwrap_or(0), full.len());
    let m = new_mutex(5);
    let (n, k) = (m.clone(), m.clone());
    let (go, ready) = (new_channel<int>(1), new_channel<int>(1));
    let (go2, ready2) = (go.clone(), ready.clone());
    let u = start(move fn() { let g = n.lock(); ready2.send(1); go2.recv(); g.value += 1; });
    ready.recv();
    start(move fn() { time.sleep_ms(60); });
    show(attempt(move fn() -> int { return k.lock().value; }));
    go.send(1);
    u.join();
    println(m.is_poisoned());
    println(m.lock().value);
}
"#, r#"
failed: deadlock: every thread waits
failed: deadlock: every thread waits
failed: deadlock: every thread waits
1 0
failed: deadlock: every thread waits
false
6
"#);
}

/// The thread that begins to wait last is not contained, but other work is.
#[test]
fn contained_work_gives_way_to_the_rest_of_the_program() {
    says("attempt_other", r#"
fn main() {
    let c = new_channel<int>(1);
    let d = c.clone();
    let t = start(move fn() {
        let d = d.clone();
        show(attempt(move fn() -> int { return d.recv().unwrap_or(0); }));
    });
    time.sleep_ms(60);
    t.join();
    let d2 = c.clone();
    show(attempt(move fn() -> int {
        parallel_for(64, d2, fn(c: *Channel<int>, i: int) { if i == 63 { c.recv(); } });
        return 0;
    }));
    let m = new_mutex(1);
    let n = m.clone();
    let g = m.lock();
    let u = start(move fn() {
        let n = n.clone();
        show(attempt(move fn() -> int { return n.lock().value; }));
    });
    time.sleep_ms(60);
    u.join();
    println(g.value);
}
"#, r#"
failed: deadlock: every thread waits
failed: deadlock: every thread waits
failed: deadlock: these wait for each other
1
"#);
}

/// The end of a loop waits for many threads, so one wait closes many circles.
/// Another thread lives on: only the circles tell that this is a deadlock.
#[test]
fn all_stuck_helpers_of_a_loop_give_way() {
    says("attempt_circles", r#"
import std.thread { AtomicInt };
import std.io;
import std.os;
fn watch() {
    start(fn() { time.sleep_ms(20000); println("it hangs"); io.flush(); os.exit(3); });
}
// The work holds the lock that helpers want, and comes to the end of the loop last.
fn below(stuck: int) -> bool {
    let m = new_mutex(0);
    let r = attempt(move fn() -> int {
        let g = m.lock();
        parallel_for(8, m, fn(m: *Mutex<int>, i: int) {
            if i >= 1 && i <= stuck { m.lock().value += 1; } else { time.sleep_ms(30); }
        });
        return 1;
    });
    // If the thread of the work itself got such an index, it locked twice.
    return r.is_err();
}
// Helpers that contain their own failures: the loop ends well.
fn inside(tries: *AtomicInt) -> bool {
    let m = new_mutex(0);
    let t = tries.clone();
    let r = attempt(move fn() -> int {
        let g = m.lock();
        let all = (m.clone(), t.clone());
        parallel_for(8, all, fn(all: (*Mutex<int>, *AtomicInt), i: int) {
            if i == 0 { time.sleep_ms(30); return; }
            let n = all.0.clone();
            if attempt(move fn() -> int { return n.lock().value; }).is_err() { all.1.add(1); }
        });
        return 1;
    });
    return r.is_ok();
}
// The loop is in the middle: main waits for a thread, that for its helpers, and those for main.
fn between() -> bool {
    let m = new_mutex(0);
    let n = m.clone();
    let g = m.lock();
    let t = spawn(move fn() -> bool {
        let k = n.clone();
        return attempt(move fn() -> int {
            parallel_for(8, k, fn(m: *Mutex<int>, i: int) { if i > 0 { m.lock().value += 1; } });
            return 1;
        }).is_err();
    });
    time.sleep_ms(30);
    return t.join();
}
fn main() {
    watch();
    let good = 0;
    for stuck in 1..8 { for i in 0..3 { if below(stuck) { good += 1; } } }
    println(good);
    let tries = new_atomic(0);
    good = 0;
    for i in 0..5 { if inside(tries) { good += 1; } }
    println(good, tries.load());
    good = 0;
    for i in 0..5 { if between() { good += 1; } }
    println(good);
}
"#, "21\n5 35\n5\n");
}

/// The value comes in the last moment of the last helper: it always counts.
#[test]
fn a_value_that_just_arrives_is_no_deadlock() {
    says("attempt_just", r#"
fn main() {
    let got = 0;
    for round in 0..3000 {
        let c = new_channel<int>(1);
        let (d, m) = (c.clone(), new_mutex(1));
        let n = m.clone();
        start(move fn() { n.lock().value += 1; d.send(round); });
        match attempt(move fn() -> int { let a = c.recv().unwrap_or(-1); return a + m.lock().value; }) {
            Ok(v) => { if v == round + 2 { got += 1; } }
            Err(why) => { println(why); }
        }
    }
    println(got);
}
"#, "3000");
}

#[test]
fn the_work_gets_only_what_nobody_else_reaches() {
    rejects("E0420", "fn main() { let n = 1; let r = attempt(fn() -> int { n = 2; return n; }); println(n); }");
    rejects("E0406", "fn work(row: *Row) -> int { return attempt(move fn() -> int { row.n = 2; return none().unwrap(); }).unwrap_or(1); } fn main() { let row = new Row { name: \"a\", n: 1 }; work(row); println(row.n); }");
    rejects("E0420", "struct View { of: *Row; } fn main() { let row = new Row { name: \"a\", n: 1 }; let view = new View { of: row }; let r = attempt(move fn() -> int { view.of.n = 2; return none().unwrap(); }); println(row.n); }");
    rejects("E0420", "fn main() { let m = new_mutex(1); let g = m.lock(); let r = attempt(move fn() -> int { g.value = 2; return 1; }); }");
    rejects("E0420", "fn main() { let m = new_mutex(1); let r = attempt(move fn() -> *Guard<int> { return m.lock(); }); }");
    rejects("E0421", "let count = 0; fn main() { let r = attempt(fn() -> int { count += 1; return none().unwrap(); }); println(count); }");
    // What the work was given ends with it.
    rejects("E0422", "fn main() { let row = new Row { name: \"a\" + \"b\", n: 1 }; let r = attempt(move fn() -> str { return row.name; }); }");
    rejects("E0423", "extern \"qsort\" fn sort(base: ptr, n: int, size: int, by: fn(ptr, ptr) -> int); fn main() { show(attempt(fn() -> int { return 1; })); }");
    // Other ways in which a function reaches C.
    rejects("E0423", "extern \"printf\" fn say(f: str, ...) -> i32; fn step() -> int { return 1; } fn main() { say(\"\", step); show(attempt(fn() -> int { return 1; })); }");
    rejects("E0423", "struct S { f: fn() -> int; } extern \"puts\" fn say(p: ptr) -> i32; fn step() -> int { return 1; } fn main() { let s = new S { f: step }; say(s as ptr); show(attempt(fn() -> int { return 1; })); }");
    // C may call a function that it finds in an object, whatever its type says.
    let app = "struct App { go: fn(int) -> int; } fn inc(x: int) -> int { return x + 1; }";
    let main = "fn main() { show(attempt(fn() -> int { return 1; })); let app = new App { go: inc };";
    rejects("E0423", &format!("{app} extern fn keep(app: *App); {main} keep(app); }}"));
    rejects("E0423", &format!("{app} extern fn keep(app: ptr); {main} keep(app as ptr); }}"));
    rejects("E0423", &format!("{app} extern fn keep(n: i32, ...); {main} keep(1, inc); }}"));
    // Without C code of its own, a program gives the object to nobody.
says("attempt_hidden", &format!("{app} {main} let raw = app as ptr; println((raw as *App).go(1)); }}"), "ok 1\n2");
}

/// Only the library of the compiler is trusted, not every directory `std`.
#[test]
fn c_code_in_a_directory_named_std_counts() {
    let dir = TestDir(temp_test_dir("attempt_own_std"));
    fs::create_dir(dir.0.join("std")).unwrap();
    fs::write(dir.0.join("std/c.qed"), "extern \"qsort\" fn sort(base: ptr, n: int, size: int, by: fn(ptr, ptr) -> int);\n").unwrap();
    let entry = dir.0.join("main.qed");
    fs::write(&entry, "import \"std/c.qed\" as c;\nimport std.thread { attempt };\nfn main() { let r = attempt(fn() -> int { return 1; }); }\n").unwrap();
    let error = qed::verify_file(&entry, VerifyMode::Hybrid, true).unwrap_err();
    assert_eq!(error.code, "E0423", "{error}");
}
