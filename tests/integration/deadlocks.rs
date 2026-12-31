//! `std/thread` ends a program whose threads can never go on, and only those.
use super::backend_audit::{check_all, modes};
use super::*;

const HEAD: &str = r#"
import std.thread { start, new_mutex, new_channel, new_atomic, parallel_for, parallel_map, spawn, Channel, Mutex, Task };
import std.option { Option };
import std.vec { Vec, new_vec };
import std.time;
"#;

/// The program ends with code 1. The first line of the message is `title`, and
/// one line starts with each of the `waits`, in any order.
fn stuck(name: &str, body: &str, title: &str, waits: &[&str]) {
    let dir = TestDir(temp_test_dir(name));
    let entry = dir.0.join("main.qed");
    fs::write(&entry, format!("{HEAD}{body}")).unwrap();
    for (mode, opts) in modes() {
        let bin = bin_path(&dir.0, "app_bin");
        qed::compile_to_binary(&entry, &bin, &opts).unwrap_or_else(|e| panic!("{name}, {mode}: {e}"));
        let run = Command::new(&bin).output().unwrap();
        let text = String::from_utf8_lossy(&run.stderr).replace("\r\n", "\n");
        assert!(!String::from_utf8_lossy(&run.stdout).contains("deadlock"), "{name}, {mode}");
        assert_eq!(run.status.code(), Some(1), "{name}, {mode}: {text}");
        let mut lines: Vec<&str> = text.lines().collect();
        assert_eq!(lines.remove(0), format!("RUNTIME CONTRACT VIOLATION: {title}"), "{name}, {mode}: {text}");
        lines.sort_unstable();
        let mut waits = waits.to_vec();
        waits.sort_unstable();
        assert_eq!(lines, waits, "{name}, {mode}: {text}");
    }
}

fn runs(name: &str, body: &str, expected: &str) {
    check_all(name, &format!("{HEAD}{body}"), expected);
}

const CIRCLE: &str = "deadlock: these wait for each other";
const ALL: &str = "deadlock: every thread waits";
/// A thread that never waits in here, so not every thread does.
const BUSY: &str = "    let busy = start(fn() { while true { time.sleep_ms(5); } });\n";

#[test]
fn threads_that_wait_for_each_others_locks_end_the_program() {
    stuck("deadlock_two", &format!(r#"
fn main() {{
{BUSY}    let (a, b) = (new_mutex(1), new_mutex(2));
    let (a2, b2) = (a.clone(), b.clone());
    let (p, q) = (new_channel<int>(1), new_channel<int>(1));
    let (p2, q2) = (p.clone(), q.clone());
    let t = start(move fn() {{
        let g = b2.lock();
        p2.send(1);
        q2.recv();
        a2.lock();
    }});
    let g = a.lock();
    q.send(1);
    p.recv();
    b.lock();
    t.join();
}}
"#), CIRCLE, &["  main.qed:17: lock() waits for the Mutex locked at main.qed:19", "  main.qed:22: lock() waits for the Mutex locked at main.qed:14"]);
    stuck("deadlock_three", &format!(r#"
fn link(a: *Mutex<int>, b: *Mutex<int>, go: *Channel<int>, ready: *Channel<int>) {{
    let g = a.lock();
    ready.send(1);
    go.recv();
    b.lock();
}}
fn run(a: *Mutex<int>, b: *Mutex<int>, go: *Channel<int>, ready: *Channel<int>) -> *Task {{
    let (a, b, go, ready) = (a.clone(), b.clone(), go.clone(), ready.clone());
    return start(move fn() {{ link(a, b, go, ready); }});
}}
fn main() {{
{BUSY}    let (a, b, c) = (new_mutex(1), new_mutex(2), new_mutex(3));
    let (go, ready) = (new_channel<int>(3), new_channel<int>(3));
    let (t, u, v) = (run(a, b, go, ready), run(b, c, go, ready), run(c, a, go, ready));
    for i in 0..3 {{ ready.recv(); }}
    for i in 0..3 {{ go.send(1); }}
    t.join();
}}
"#), CIRCLE, &["  main.qed:11: lock() waits for the Mutex locked at main.qed:8"; 3]);
}

#[test]
fn a_circle_may_be_long() {
    const MANY: usize = 60;
    let line = "  main.qed:14: lock() waits for the Mutex locked at main.qed:12";
    let mut waits = vec![line; 16];
    waits.push("  and more");
    stuck("deadlock_long", &format!(r#"
fn main() {{
{BUSY}    let (go, ready) = (new_channel<int>({MANY}), new_channel<int>({MANY}));
    let all: *Vec<*Mutex<int>> = new_vec();
    for i in 0..{MANY} {{ all.push(new_mutex(i)); }}
    for i in 0..{MANY} {{ let (a, b) = (all.get(i).clone(), all.get((i + 1) % {MANY}).clone()); let (go2, ready2) = (go.clone(), ready.clone()); start(move fn() {{ let g = a.lock();
        ready2.send(1); go2.recv();
        b.lock(); }}); }}
    for i in 0..{MANY} {{ ready.recv(); }}
    for i in 0..{MANY} {{ go.send(1); }}
    while true {{ time.sleep_ms(5); }}
}}
"#), CIRCLE, &waits);
}

#[test]
fn a_circle_may_lead_through_a_join() {
    stuck("deadlock_join", &format!(r#"
fn main() {{
{BUSY}    let a = new_mutex(1);
    let b = a.clone();
    let g = a.lock();
    let t = start(move fn() {{
        b.lock();
    }});
    t.join();
}}
"#), CIRCLE, &["  main.qed:13: lock() waits for the Mutex locked at main.qed:11", "  main.qed:15: join() waits for the end of a thread"]);
}

#[test]
fn a_thread_cannot_lock_twice() {
    stuck("deadlock_self", r#"
fn main() {
    let a = new_mutex(1);
    let g = a.lock();
    a.lock();
}
"#, "this thread already holds the lock of the Mutex (main.qed:10)", &[]);
}

#[test]
fn a_program_in_which_every_thread_waits_ends() {
    stuck("deadlock_channel", r#"
fn main() {
    let c = new_channel<int>(1);
    let d = c.clone();
    let t = start(move fn() {
        d.recv();
    });
    t.join();
}
"#, ALL, &["  main.qed:11: recv() waits for a value in an empty channel", "  main.qed:13: join() waits for the end of a thread"]);
    // The last one that could help ends.
    stuck("deadlock_last", r#"
fn main() {
    let c = new_channel<int>(1);
    let d = c.clone();
    start(move fn() { time.sleep_ms(30); d.len(); });
    c.recv();
}
"#, ALL, &["  main.qed:11: recv() waits for a value in an empty channel"]);
    stuck("deadlock_full", r#"
fn main() {
    let c = new_channel<int>(2);
    for i in 0..3 {
        c.send(i);
    }
}
"#, ALL, &["  main.qed:10: send() waits for room in a full channel"]);
}

#[test]
fn a_long_wait_is_no_deadlock() {
    runs("deadlock_none", r#"
fn main() {
    let c = new_channel<int>(1);
    let d = c.clone();
    let sleeper = start(move fn() { time.sleep_ms(60); d.send(7); });
    match c.recv() { Some(v) => { println(v); } None => {} }
    sleeper.join();
    // A busy thread, and one that holds a lock while it sleeps.
    let m = new_mutex(0);
    let (n, e) = (m.clone(), c.clone());
    let holder = start(move fn() { let g = n.lock(); e.send(1); time.sleep_ms(30); g.value = 5; });
    c.recv();
    println(m.lock().value);
    holder.join();
    // Closing helps those that wait.
    let f = c.clone();
    let t = spawn(move fn() -> bool { return f.recv().is_none(); });
    time.sleep_ms(20);
    c.close();
    println(t.join());
}
"#, "7\n5\ntrue\n");
}

/// Everybody waits most of the time, but somebody always goes on.
#[test]
fn much_waiting_is_no_deadlock() {
    runs("deadlock_stress", r#"
fn main() {
    let ring: *Vec<*Channel<int>> = new_vec();
    for i in 0..5 { ring.push(new_channel(1)); }
    let total = new_mutex(0);
    let tasks: *Vec<*Task> = new_vec();
    for i in 0..5 {
        let (from, to, sum) = (ring[i].clone(), ring[(i + 1) % 5].clone(), total.clone());
        tasks.push(start(move fn() {
            for k in 0..400 {
                match from.recv() { Some(v) => { sum.lock().value += v; to.send(v); } None => {} }
            }
        }));
    }
    ring[0].send(1);
    while tasks.len > 0 { let t = tasks.pop(); t.join(); }
    println(total.lock().value);
    for round in 0..20 {
        parallel_for(50, total, fn(sum: *Mutex<int>, i: int) { sum.lock().value += 1; });
    }
    println(total.lock().value);
    let short: *Vec<*Task> = new_vec();
    for i in 0..200 {
        let sum = total.clone();
        start(move fn() { sum.lock().value += 1; });
        let done = new_channel<int>(1);
        let say = done.clone();
        start(move fn() { say.send(1); });
        done.recv();
    }
}
"#, "2000\n3000\n");
}

/// C code may have threads that nobody counted, so only circles are certain.
#[test]
fn a_program_with_its_own_c_code_may_wait_for_it() {
    if cfg!(windows) {
        return;
    }
    let dir = TestDir(temp_test_dir("deadlock_foreign"));
    let entry = dir.0.join("main.qed");
    fs::write(&entry, format!(r#"{HEAD}
extern "watch" fn watch();
fn main() {{
    watch();
    let c = new_channel<int>(1);
    c.recv();
}}
"#)).unwrap();
    let native = dir.0.join("native.c");
    fs::write(&native, "#include <pthread.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <unistd.h>\nstatic void *run(void *x) { usleep(100000); puts(\"C goes on\"); exit(0); return x; }\nvoid watch(void) { pthread_t t; pthread_create(&t, 0, run, 0); }\n").unwrap();
    let bin = bin_path(&dir.0, "app_bin");
    let opts = BuildOptions { extra_c_files: vec![native], ..Default::default() };
    qed::compile_to_binary(&entry, &bin, &opts).unwrap();
    let run = Command::new(&bin).output().unwrap();
    assert_eq!((run.status.code(), &*String::from_utf8_lossy(&run.stdout)), (Some(0), "C goes on\n"));
}

/// The report prints the places that the locks and waits kept, maybe long after
/// the call. So no text of the program, which may end, gets in there.
#[test]
fn no_call_gives_its_place_itself() {
    use super::prover_audit::verify;
    let head = format!("{HEAD}import std.thread as th;\nfn name(i: int) -> str {{ return f\"a_long_dynamic_name_{{i}}\"; }}\nfn same(s: int, i: int) -> int {{ return i; }}\nfn nothing(s: int, i: int) {{ }}\n");
    let setup = "let m = new_mutex(1); let c: *Channel<int> = new_channel(1);";
    let calls = [
        ("m.lock(#)", "expects 0 argument(s), got 1"),
        ("m.reset(2, #)", "expects 1 argument(s), got 2"),
        ("m.is_poisoned(#)", "expects 0 argument(s), got 1"),
        ("c.send(1, #)", "expects 1 argument(s), got 2"),
        ("c.recv(#)", "expects 0 argument(s), got 1"),
        ("spawn(fn() -> int { return 1; }).join(#)", "expects 0 argument(s), got 1"),
        ("start(fn() { }).join(#)", "expects 0 argument(s), got 1"),
        ("parallel_for(3, 1, nothing, #)", "expects 3 argument(s), got 4"),
        ("parallel_for<int>(3, 1, nothing, #)", "expects 3 argument(s), got 4"),
        ("parallel_map(3, 1, same, #)", "expects 3 argument(s), got 4"),
        ("th.parallel_map<int, int>(3, 1, same, #)", "expects 3 argument(s), got 4"),
        ("locked(m)", "expects 0 argument(s), got 1"),
    ];
    let rejects = |body: &str, code: &str, message: &str| {
        let source = format!("{head}fn locked<T>(m: *T) {{ m.lock(name(1)); }}\nfn main() {{ {setup} {body}; }}\n");
        match verify(&source, VerifyMode::Hybrid) {
            Ok(_) => panic!("accepted: {body}"),
            Err(e) => assert!(e.code == code && e.message.contains(message), "{body}: {e}"),
        }
    };
    for (call, message) in calls {
        // A text that lasts is no exception.
        rejects(&call.replace('#', "name(1)"), "E0318", message);
        rejects(&call.replace('#', "\"main.qed:1\""), "E0318", message);
    }
    rejects("let f = m.lock", "E0313", "no field 'lock'");
    rejects("let f = parallel_for", "E0309", "parallel_for");
    rejects("th.c_lock(th.c_mutex(), name(1))", "E0420", "may call its C functions");
    rejects("let f = th.c_lock", "E0420", "cannot be used as a value");

    // Wrapped, the place is that of the call in the function.
    runs("place_wrapped", r#"
fn main() {
    let m = new_mutex(20);
    let read = fn(m: *Mutex<int>) -> int { return m.lock().value; };
    println(read(m) + read(m));
}
"#, "40\n");
}
