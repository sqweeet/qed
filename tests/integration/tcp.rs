//! `std/tcp`: connections between threads of one program, and `os.catch_stop`.
use super::*;
use backend_audit::check_all;

const HEAD: &str = r#"
import std.tcp { listen, connect, Listener, Conn, NetError };
import std.thread { spawn, start, new_channel, new_mutex, Channel };
import std.os;
fn opened(own r: Result<*Listener, NetError>) -> *Listener { return match move r { Ok(l) => l, Err(e) => { println(e); os.exit(3); null } }; }
fn joined(port: int) -> *Conn { return match connect("127.0.0.1", port, 5000) { Ok(c) => c, Err(e) => { println(e); os.exit(4); null } }; }
fn taken(l: *Listener) -> *Conn { return match l.accept_for(5000) { Ok(c) => c, Err(e) => { println(e); os.exit(5); null } }; }
"#;

fn runs(name: &str, body: &str, expected: &str) {
    check_all(name, &format!("{HEAD}{body}"), expected);
}

fn rejects(code: &str, body: &str) {
    let dir = TestDir(temp_test_dir("tcp"));
    let path = dir.0.join("main.qed");
    fs::write(&path, format!("{HEAD}{body}")).unwrap();
    let error = qed::verify_file(&path, VerifyMode::Hybrid, true).map(|_| ()).expect_err(body);
    assert_eq!(error.code, code, "{body}\n{error}");
}

#[test]
fn tcp_talks_and_reports_what_went_wrong() {
    runs("tcp_talks", r#"
fn answer(l: *Listener) -> Result<int, NetError> {
    let c = l.accept_for(5000)?;
    c.set_deadline(5000);
    let buf = make u8[16];
    let n = c.read(buf)?;
    println(n, buf[..n], c.peer().starts_with("127.0.0.1:"));
    return c.write("pong");
}
fn main() {
    let l = opened(listen("127.0.0.1", 0));
    let port = l.port();
    let client = spawn(move fn() -> str {
        let c = joined(port);
        c.set_deadline(5000);
        let sent = c.write_bytes([0, 1, 255]);
        let b = make u8[100];
        let first = c.read(b);
        return f"{sent} {first} {c.read(b)} {c.read(make u8[0])}";
    });
    println(answer(l));
    println(client.join());
    println(match listen("127.0.0.1", port) { Ok(x) => "two listeners", Err(e) => f"{e}" });
    println(match l.accept_for(20) { Ok(x) => "a client", Err(e) => f"{e}" });
    l.close();
    println(match connect("127.0.0.1", port, 5000) { Ok(x) => "connected", Err(e) => f"{e}" });
    println(match listen("127.0.0.1", 70000) { Ok(x) => "listens", Err(e) => f"{e}" });
}
"#, "3 [0, 1, 255] true\nOk(4)\nOk(3) Ok(4) Ok(0) Ok(0)\nInUse\nTimeout\nRefused\nFailed\n");
}

/// The deadline covers all calls together, and a client that reads nothing
/// cannot hold a writer for longer.
#[test]
fn tcp_deadlines_end_reads_and_writes() {
    runs("tcp_deadline", r#"
fn main() {
    let l = opened(listen("127.0.0.1", 0));
    let client = joined(l.port());
    let c = taken(l);
    c.set_deadline(60);
    println(c.read(make u8[4]), c.wait_readable(1));
    let large = make u8[30000000];
    c.set_deadline(200);
    println(c.write_bytes(large));
    c.set_deadline(0);
    println(c.write("late"));
    c.set_deadline(-9223372036854775807);
    println(c.read(make u8[4]));
    c.set_deadline(9223372036854775807);
    let _ = client.write("late");
    println(c.wait_readable(5000));
    c.set_deadline(0);
    println(c.read(make u8[9]));       // too late, although the bytes are there
    c.clear_deadline();
    println(c.read(make u8[9]), match l.accept_for(-1) { Ok(x) => "a client", Err(e) => f"{e}" });
    client.finish();
    println(c.read(make u8[9]));
}
"#, "Err(Timeout) false\nErr(Timeout)\nErr(Timeout)\nErr(Timeout)\ntrue\nErr(Timeout)\nOk(4) Timeout\nOk(0)\n");
}

/// Everything arrives once and in order, also bytes that are no text, and the
/// connections go through a channel to other threads.
#[test]
fn tcp_connections_move_between_threads() {
    runs("tcp_threads", r#"
fn sum(c: *Conn) -> int {
    let total = 0;
    let b = make u8[5000];
    loop {
        match c.read(b) {
            Ok(n) => { if n == 0 { return total; } for i in 0..n { total += b[i] as int; } }
            Err(e) => return -1,
        }
    }
    return total;
}
fn main() {
    let l = opened(listen("127.0.0.1", 0));
    let port = l.port();
    let jobs: *Channel<*Conn> = new_channel(4);
    let total = new_mutex(0);
    let threads: *Vec<*std.thread.Task> = new_vec();
    for i in 0..3 {
        let mine = jobs.clone();
        let all = total.clone();
        threads.push(start(move fn() {
            while let Some(c) = mine.recv() { let n = sum(c); all.lock().value += n; }
        }));
    }
    threads.push(start(move fn() {
        for i in 0..20 {
            let c = joined(port);
            let text = new_strbuf();
            for k in 0..30000 { text.append_byte((k % 3) as u8); }
            println(c.write_buf(text) == Ok(30000));
        }
    }));
    for i in 0..20 { jobs.send(taken(l)); }
    jobs.close();
    while threads.len > 0 { threads.pop().join(); }
    println(total.lock().value);
}
"#.replace("std.thread.Task", "Task").replace("fn sum", "import std.thread { Task };\nfn sum").as_str(), &("true\n".repeat(20) + "600000\n"));
}

#[test]
fn tcp_handles_are_closed_once() {
    rejects("E0406", "fn main() { let l = opened(listen(\"\", 0)); l.close(); println(l.port()); }");
    rejects("E0317", "fn main() { let l = opened(listen(\"\", 0)); let m = l.clone(); }");
    rejects("E0317", "struct S { own c: *Conn; } fn main() { let l = opened(listen(\"\", 0)); let s = new S { c: taken(l) }; let t = s.clone(); }");
    rejects("E0420", "fn main() { let l = opened(listen(\"\", 0)); let c = taken(l); let d = new Conn { core: c.core, release: c.release }; }");
    rejects("E0420", "fn main() { let l = opened(listen(\"\", 0)); println(l.core == null); }");
    rejects("E0406", "fn main() { let l = opened(listen(\"\", 0)); let c = taken(l); let q: *Channel<*Conn> = new_channel(1); q.send(c); c.finish(); }");
}

/// C writes into the buffer, which the compiler does not see by itself.
#[test]
fn tcp_reads_into_no_constant() {
    rejects("E0320", "const TABLE: u8[] = [1, 2, 3]; fn main() { let l = opened(listen(\"\", 0)); println(taken(l).read(TABLE)); }");
    rejects("E0320", "const TABLE: u8[] = [1, 2, 3]; fn main() { let l = opened(listen(\"\", 0)); println(taken(l).read_at(TABLE, 1)); }");
}

/// The first request only sets the flag, the second one ends the program.
#[cfg(unix)]
#[test]
fn a_program_can_finish_when_it_is_asked_to_stop() {
    use std::io::{BufRead, BufReader};
    let dir = TestDir(temp_test_dir("stop"));
    let source = dir.0.join("main.qed");
    fs::write(&source, r#"
import std.os;
import std.io;
import std.time;
fn main() -> int {
    println(os.catch_stop(), os.stop_requested());
    io.flush();
    while !os.stop_requested() { time.sleep_ms(1); }
    println("stopping");
    io.flush();
    if os.args().len > 0 { time.sleep_ms(20000); }
    return 5;
}
"#).unwrap();
    for backend in ["c", "asm"] {
        let bin = bin_path(&dir.0, backend);
        let out = Command::new(env!("CARGO_BIN_EXE_qedc")).args(["build", source.to_str().unwrap(), "--backend", backend, "-o"]).arg(&bin).output().unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        for (args, signals, code) in [(vec![], ["-TERM", ""], 5), (vec!["hang"], ["-INT", "-TERM"], 128 + 15)] {
            let mut child = Command::new(&bin).args(args).stdout(std::process::Stdio::piped()).spawn().unwrap();
            let mut lines = BufReader::new(child.stdout.take().unwrap()).lines();
            assert_eq!(lines.next().unwrap().unwrap(), "true false");
            for signal in signals.into_iter().filter(|s| !s.is_empty()) {
                assert!(Command::new("kill").args([signal, &child.id().to_string()]).status().unwrap().success());
                if signal == signals[0] { assert_eq!(lines.next().unwrap().unwrap(), "stopping"); }
            }
            assert_eq!(child.wait().unwrap().code(), Some(code), "{backend}");
        }
    }
}
