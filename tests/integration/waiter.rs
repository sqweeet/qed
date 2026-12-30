//! `Waiter` of `std/tcp`: many connections, few threads.
use super::*;
use backend_audit::check_all;

const HEAD: &str = r#"
import std.tcp { listen, connect, new_waiter, Listener, Conn, Waiter, Parked, Event, NetError };
import std.thread { spawn, start, new_mutex, new_atomic, Guard, Task };
import std.time;
fn opened() -> *Listener { return listen("127.0.0.1", 0).unwrap(); }
fn joined(port: int) -> *Conn { return connect("127.0.0.1", port, 5000).unwrap(); }
"#;

fn runs(name: &str, body: &str, expected: &str) {
    check_all(name, &format!("{HEAD}{body}"), expected);
}

fn rejects(code: &str, body: &str) {
    let dir = TestDir(temp_test_dir("waiter"));
    let path = dir.0.join("main.qed");
    fs::write(&path, format!("{HEAD}{body}")).unwrap();
    let error = qed::verify_file(&path, VerifyMode::Hybrid, true).map(|_| ()).expect_err(body);
    assert_eq!(error.code, code, "{body}\n{error}");
}

/// A connection comes back once, with its value and the reason.
#[test]
fn waiter_gives_connections_back() {
    runs("waiter_back", r#"
fn show(own p: Option<*Parked<str>>) {
    match move p {
        Some(p) => println(p.value, p.event, p.conn.try_read(make u8[8], 0)),
        None => println("nobody"),
    }
}
fn main() {
    let l = opened();
    let w: *Waiter<str> = new_waiter();
    show(w.next_for(20));
    let clients: *Vec<*Conn> = new_vec();
    for i in 0..5 {
        clients.push(joined(l.port()));
        let c = l.accept_for(5000).unwrap();
        println(c.try_read(make u8[8], 0));
        if i == 1 { c.set_deadline(60); }
        w.park_read(c, f"client {i}");
    }
    show(w.next());                       // 1: its time is over
    clients[2].write("hello").unwrap();
    show(w.next());
    clients[3].finish();                  // half closed
    show(w.next());
    clients[4].write("bye").unwrap();
    clients.pop().close();                // gone, but its last words are here
    show(w.next());
    println(w.len());
    w.close();
    show(w.next());
    show(w.next());
    clients.push(joined(l.port()));
    w.park_read(l.accept_for(5000).unwrap(), f"late");
    show(w.next());
    show(w.next_for(1000));
    clients.push(joined(l.port()));
    w.clone().park_write(l.accept_for(5000).unwrap(), f"never taken");
    println(w.len());
}
"#, "nobody\nOk(None)\nOk(None)\nOk(None)\nOk(None)\nOk(None)\nclient 1 TimedOut Err(Timeout)\nclient 2 Ready Ok(Some(5))\n\
client 3 Ready Ok(Some(0))\nclient 4 Ready Ok(Some(3))\n1\nclient 0 Stopped Ok(None)\nnobody\nlate Stopped Ok(None)\nnobody\n1\n");
}

/// The same connection many times, in two waiters, for reading and for writing.
#[test]
fn waiter_takes_a_connection_again() {
    runs("waiter_again", r#"
fn main() {
    let l = opened();
    let a: *Waiter<int> = new_waiter();
    let b: *Waiter<int> = new_waiter();
    let client = joined(l.port());
    let c = l.accept_for(5000).unwrap();
    c.set_deadline(20000);
    let sum = 0;
    for i in 0..30 {
        if i % 3 == 0 { a.park_write(c, i); } else if i % 3 == 1 { a.park_read(c, i); } else { b.park_read(c, i); }
        if i % 3 != 0 { client.write("x").unwrap(); }
        let p = if i % 3 == 2 { b.next().unwrap() } else { a.next().unwrap() };
        assert(p.event == Event.Ready);
        sum += p.value;
        if i % 3 != 0 { assert(p.conn.try_read(make u8[8], 0).unwrap().unwrap() == 1); }
        c = move p.conn;
    }
    println(sum);
    // A client that does not read: writing stops, and goes on when it reads.
    let big = new_strbuf();
    for i in 0..1000000 { big.append("0123456789"); }
    let sent = 0;
    let waits = 0;
    let reader = start(move fn() {
        time.sleep_ms(50);
        let buf = make u8[65536];
        while client.read(buf).unwrap() > 0 {}
    });
    while sent < big.len {
        let n = c.try_write_buf(big, sent).unwrap();
        sent += n;
        if n > 0 { continue; }
        waits += 1;
        a.park_write(c, 0);
        c = move a.next().unwrap().conn;
    }
    println(sent, waits > 0);
    c.close();
    reader.join();
}
"#, "435\n10000000 true\n");
}

/// 1,000 connections that say nothing, some that vanish, and load, for four
/// threads. Every connection ends once.
#[test]
fn waiter_keeps_a_thousand_connections() {
    runs("waiter_thousand", r#"
fn main() {
    let l = opened();
    let port = l.port();
    let w: *Waiter<int> = new_waiter();
    let ended = new_atomic(0);
    let answers = new_atomic(0);
    let workers: *Vec<*Task> = new_vec();
    for i in 0..4 {
        let mine = w.clone();
        let done = ended.clone();
        let count = answers.clone();
        workers.push(start(move fn() {
            let buf = make u8[64];
            while let Some(p) = mine.next() {
                if p.event == Event.Ready {
                    if let Ok(n) = p.conn.try_read(buf, 0) {
                        if n.is_none() || n.unwrap() > 0 {
                            if n.is_some() { let _ = p.conn.write_bytes(buf[..n.unwrap()]); count.add(1); }
                            mine.park_read(move p.conn, p.value);
                            continue;
                        }
                    }
                }
                done.add(1);
            }
        }));
    }
    let clients = spawn(move fn() -> int {
        let idle: *Vec<*Conn> = new_vec();
        for i in 0..1000 { idle.push(joined(port)); }
        let buf = make u8[64];
        for round in 0..200 {
            let a = joined(port);
            a.set_deadline(20000);
            for i in 0..5 { a.write("ping").unwrap(); assert(a.read(buf).unwrap() == 4); }
            if round % 2 == 0 { a.write("last words").unwrap(); }
        }
        // Everybody is still there.
        for c in idle { c.set_deadline(20000); c.write("me").unwrap(); assert(c.read(buf).unwrap() == 2); }
        return idle.len;
    });
    for i in 0..1200 { w.park_read(l.accept_for(20000).unwrap(), i); }
    println(clients.join());
    while ended.load() < 1200 { time.sleep_ms(1); }
    println(w.len(), answers.load() >= 2000);
    w.close();
    while workers.len > 0 { workers.pop().join(); }
    println(ended.load());
}
"#, "1000\n0 true\n1200\n");
}

/// What is parked comes back in another thread, so it must own all it has.
#[test]
fn waiter_takes_only_what_nobody_else_has() {
    let with = |ty: &str, park: &str| format!("struct Name {{ text: str; }}\nstruct Mine {{ own text: str; }}\nfn main() {{\n    let w: *Waiter<{ty}> = new_waiter();\n    let c = joined(1);\n    let s = f\"a{{1}}\";\n    let m = new_mutex(1);\n    {park}\n}}\n");
    rejects("E0420", &with("*Name", "w.park_read(c, new Name { text: s });"));
    rejects("E0420", &with("*Name", "w.park_write(c, new Name { text: s });"));
    rejects("E0420", &with("*Guard<int>", "w.park_read(c, m.lock());"));
    rejects("E0420", &with("ptr", "w.park_read(c, null);"));
    rejects("E0420", &with("int", "println(w.core == null);"));
    rejects("E0406", &with("str", "w.park_read(c, s); println(s);"));
    rejects("E0406", &with("int", "w.park_read(c, 1); println(c.peer());"));
    rejects("E0406", &with("*Mine", "let v = new Mine { text: s }; w.park_read(c, v); v.text = f\"b\";"));
    // The same through a generic function, and in a program without threads.
    rejects("E0420", "struct Name { text: str; }\nfn via<T>(w: *Waiter<T>, own c: *Conn, own v: T) { w.park_read(c, v); }\n\
        fn main() { let w: *Waiter<*Name> = new_waiter(); let s = f\"a{1}\"; via(w, joined(1), new Name { text: s }); }");
}
