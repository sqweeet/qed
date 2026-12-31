//! A message for stderr is one write, so nothing of another thread gets in
//! between. The programs here get a stderr that keeps the bounds of writes.
use super::backend_audit::modes;
use super::*;
use std::process::Stdio;

/// Runs the program and gives every write to its stderr.
#[cfg(unix)]
fn writes(bin: &Path) -> Vec<Vec<u8>> {
    use std::os::{fd::OwnedFd, unix::net::UnixDatagram};
    let (ours, theirs) = UnixDatagram::pair().unwrap();
    let status = Command::new(bin).stdout(Stdio::null()).stderr(OwnedFd::from(theirs)).status().unwrap();
    assert!(status.success(), "{status}");
    ours.set_nonblocking(true).unwrap();
    let mut buffer = vec![0; 1 << 16];
    std::iter::from_fn(|| ours.recv(&mut buffer).ok().map(|n| buffer[..n].to_vec())).collect()
}

#[cfg(windows)]
fn writes(bin: &Path) -> Vec<Vec<u8>> {
    use std::{ffi::c_void, io::Read, os::windows::io::FromRawHandle};
    #[link(name = "kernel32")]
    extern "system" {
        fn CreateNamedPipeW(name: *const u16, open: u32, mode: u32, most: u32, out: u32, into: u32, wait: u32, security: *const c_void) -> *mut c_void;
    }
    static COUNT: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);
    let count = COUNT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let name = format!(r"\\.\pipe\qed-whole-{}-{count}", std::process::id());
    let wide: Vec<u16> = name.encode_utf16().chain([0]).collect();
    // Only for reading; messages when written (4) and when read (2).
    let pipe = unsafe { CreateNamedPipeW(wide.as_ptr(), 1, 4 | 2, 1, 1 << 16, 1 << 16, 0, std::ptr::null()) };
    assert_ne!(pipe as isize, -1, "{}", std::io::Error::last_os_error());
    let mut ours = unsafe { fs::File::from_raw_handle(pipe) };
    let theirs = fs::OpenOptions::new().write(true).open(&name).unwrap();
    // The command is gone after this line, and our copy of its stderr with it.
    let mut child = Command::new(bin).stdout(Stdio::null()).stderr(theirs).spawn().unwrap();
    let mut buffer = vec![0; 1 << 16];
    let mut all = vec![];
    loop {
        match ours.read(&mut buffer).unwrap() {
            0 => break,
            n => all.push(buffer[..n].to_vec()),
        }
    }
    let status = child.wait().unwrap();
    assert!(status.success(), "{status}");
    all
}

#[test]
fn every_message_is_one_write() {
    // Text mode of Windows cuts at 5 KB; a datagram of macOS holds only 2 KB.
    let long = "long ".repeat(if cfg!(windows) { 2000 } else { 250 });
    let body = format!(
        r#"import std.thread {{ attempt, new_atomic }};
import std.io;
fn half(n: int) -> int requires n % 2 == 0 {{ return n / 2; }}
fn main() {{
    let zero = new_atomic(0).load();
    let _ = attempt(move fn() -> int {{ assert(zero == 1, "odd"); return 1; }});
    let _ = attempt(move fn() -> int {{ assert(zero == 1, "even"); return 1; }});
    let _ = attempt(move fn() -> int {{ if zero == 0 {{ panic("two\nlines"); }} return 1; }});
    let _ = attempt(move fn() -> int {{ if zero == 0 {{ panic("{long}"); }} return 1; }});
    let _ = attempt(move fn() -> int {{ return half(zero + 3); }});
    let _ = attempt(move fn() -> int {{ return 1 / zero; }});
    eprintln("built in", zero);
    io.eprintln("of std.io");
}}
"#
    );
    let expected = [
        "ASSERTION FAILED (main.qed:6): odd\n",
        "ASSERTION FAILED (main.qed:7): even\n",
        "PANIC (main.qed:8): two\nlines\n",
        &format!("PANIC (main.qed:9): {long}\n"),
        "RUNTIME CONTRACT VIOLATION: precondition 'n % 2 == 0' of 'half' failed at main.qed:10\n",
        "RUNTIME CONTRACT VIOLATION: division by zero\n",
        "built in 0\n",
        "of std.io\n",
    ]
    .map(|text| if cfg!(windows) { text.replace('\n', "\r\n") } else { text.to_string() });
    let dir = TestDir(temp_test_dir("whole_messages"));
    let entry = dir.0.join("main.qed");
    fs::write(&entry, body).unwrap();
    for (mode, opts) in modes() {
        let bin = bin_path(&dir.0, "app_bin");
        qed::compile_to_binary(&entry, &bin, &opts).unwrap_or_else(|e| panic!("{mode}: {e}"));
        let got: Vec<_> = writes(&bin).iter().map(|text| String::from_utf8_lossy(text).into_owned()).collect();
        assert_eq!(got, expected, "{mode}");
    }
}

/// The engine of `Waiter` has a failure of its own.
#[cfg(unix)]
#[test]
fn a_waiter_that_cannot_start_says_so_on_stderr() {
    let source = r#"
import std.tcp { listen, Listener, Waiter, new_waiter, Conn };
import std.vec { new_vec };
fn main() {
    let open = new_vec<*Listener>();
    while true {
        match listen("127.0.0.1", 0) { Ok(l) => { open.push(l); } Err(e) => { break; } }
    }
    print("before ");
    let w: *Waiter<*Conn> = new_waiter();
    println("never");
}
"#;
    let dir = TestDir(temp_test_dir("waiter_says"));
    let entry = dir.0.join("main.qed");
    fs::write(&entry, source).unwrap();
    let bin = bin_path(&dir.0, "app_bin");
    qed::compile_to_binary(&entry, &bin, &BuildOptions::default()).unwrap_or_else(|e| panic!("{e}"));
    let run = Command::new("sh").args(["-c", "ulimit -n 40; exec \"$0\""]).arg(&bin).output().unwrap();
    let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).into_owned();
    let failure = "RUNTIME CONTRACT VIOLATION: cannot create a waiter\n".to_string();
    assert_eq!((run.status.code(), text(&run.stdout), text(&run.stderr)), (Some(1), "before ".to_string(), failure));
}
