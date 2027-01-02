//! A program compiled as several C texts behaves like one compiled as a single
//! text, and an edit leaves the other objects in the cache valid.
use super::*;

#[path = "units/cache.rs"]
mod cache;
#[path = "units/pool.rs"]
mod pool;

const SHAPES: &str = r#"
import std.vec { Vec };
struct Item { own name: str; size: int; }
struct Node { own next: *Node; own item: Item; }
enum Kind { Empty, Text(str), Many(*Vec<str>) }
let made = 0;
let log: *Vec<str> = new_vec();
const PRIMES: int[] = [2, 3, 5, 7, 11];
const NAMES: str[] = ["one", "two\\\"q__qed_drop_1\\\""];
fn count() -> int { return made; }
fn note(s: str) { log.push(s.clone()); made += 1; }
fn log_len() -> int { return log.len; }
fn build(n: int) -> *Item { note("make"); return new Item { name: f"item{n}", size: n }; }
fn chain(n: int) -> *Node {
    let head: *Node = null;
    for i in 0..n { head = new Node { next: head, item: Item { name: f"n{i}", size: i } }; }
    return head;
}
fn kind(n: int) -> Kind {
    if n == 0 { return Kind.Empty; }
    if n == 1 { return Kind.Text(f"t{n}"); }
    let v: *Vec<str> = new_vec();
    for i in 0..n { v.push(f"k{i}"); }
    return Kind.Many(v);
}
fn weight(k: Kind) -> int {
    match k { Kind.Empty => { return 0; } Kind.Text(s) => { return s.len; } Kind.Many(v) => { return v.len; } }
}
fn twice(n: int) -> int { return n * 2; }
fn doubler() -> fn(int) -> int { return twice; }
fn primes() -> int[] { return PRIMES; }
fn adder(n: int) -> closure(int) -> int { return fn(x: int) -> int => x + n; }
fn biggest<T>(items: T[], size: fn(T) -> int) -> int {
    let best = -1;
    for item in items { if size(item) > best { best = size(item); } }
    return best;
}
"#;

/// Long enough for a unit of its own.
fn padding(prefix: &str, count: usize) -> String {
    let body = |i: usize| format!("fn {prefix}{i}(a: int) -> int {{ let s = a; for i in 0..{i} {{ if (s ^ i) % 3 == 1 {{ s = s * 3 + i; }} else {{ s = s - i; }} }} println(\"{prefix}\", s); return s; }}\n");
    let calls: String = (0..count).map(|i| format!("    s ^= {prefix}{i}(s);\n")).collect();
    (0..count).map(body).collect::<String>() + &format!("fn {prefix}_all() -> int {{\n    let s = 1;\n{calls}    return s;\n}}\n")
}

const MAIN: &str = r#"
import shapes as shapes;
import other as other;
import std.map { Map };
import std.sort as sort;

fn main() {
    let item = shapes.build(3);
    println(item.name, item.size, shapes.count(), shapes.made, other.seen());
    let list = shapes.chain(4);
    println(list.item.name, list.next.item.name);
    println(shapes.weight(shapes.kind(0)), shapes.weight(shapes.kind(1)), shapes.weight(shapes.kind(5)));
    println(shapes.doubler() == shapes.twice, other.same(shapes.twice), shapes.doubler()(21));
    println(shapes.primes().ptr == shapes.PRIMES.ptr, other.table().ptr == shapes.PRIMES.ptr, shapes.NAMES[1]);
    println(shapes.adder(5)(1), other.apply(shapes.adder(7)));
    println(shapes.biggest<str>(["a", "bcd", "ef"], fn(s: str) -> int => s.len));
    let ages: *Map<str, int> = new_map();
    for i in 0..50 { ages[f"k{i % 7}"] = i; }
    println(ages.len, ages["k3"], shapes.log_len());
    println(shapes.pad_all() ^ other.far_all());
}

test "both modules" {
    shapes.note("t");
    assert(shapes.log_len() == 1 && other.seen() == 1);
    assert(other.same(shapes.twice));
}
"#;

const OTHER: &str = r#"
import shapes as shapes;
fn seen() -> int { return shapes.made; }
fn same(f: fn(int) -> int) -> bool { return f == shapes.twice; }
fn table() -> int[] { return shapes.PRIMES; }
fn apply(f: closure(int) -> int) -> int { shapes.note("apply"); return f(1); }
"#;

struct Program(TestDir);

impl Program {
    fn new() -> Self {
        let program = Self(TestDir(temp_test_dir("units")));
        program.write("shapes.qed", &(SHAPES.to_string() + &padding("pad", 24)));
        program.write("other.qed", &(OTHER.to_string() + &padding("far", 24)));
        program.write("main.qed", MAIN);
        program
    }

    fn write(&self, name: &str, text: &str) {
        fs::write(self.0 .0.join(name), text).unwrap();
    }

    fn qedc(&self, args: &[&str], vars: &[(&str, &str)]) -> String {
        let out = self.output(args, vars);
        assert!(out.status.success(), "{args:?}: {out:?}");
        String::from_utf8_lossy(&out.stdout).replace("\r\n", "\n")
    }

    fn output(&self, args: &[&str], vars: &[(&str, &str)]) -> std::process::Output {
        Command::new(env!("CARGO_BIN_EXE_qedc"))
            .current_dir(&self.0 .0)
            .env_remove("CPATH")
            .env("QED_CACHE_DIR", self.0 .0.join("cache"))
            .envs(vars.iter().copied())
            .args(args)
            .output()
            .unwrap()
    }

    fn objects(&self) -> Vec<PathBuf> {
        let Ok(files) = fs::read_dir(self.0 .0.join("cache/objects")) else { return Vec::new() };
        files.flatten().map(|f| f.path()).filter(|p| p.extension().is_some_and(|e| e == "o")).collect()
    }
}

#[test]
fn units_behave_like_one_text() {
    let p = Program::new();
    let split = p.qedc(&["run", "main.qed"], &[]);
    let start = "item3 3 1 1 1\nn3 n2\n0 2 5\ntrue true 42\ntrue true two\\\"q__qed_drop_1\\\"\n6 8\n3\n7 45 2\n";
    assert!(split.starts_with(start), "{split}");
    assert!(p.objects().len() >= 4, "{:?}", p.objects());
    // Only the last one is cut.
    for flags in [&[][..], &["--emit-asm", "whole.s"], &["--quick"]] {
        p.qedc(&[&["build", "main.qed", "-o", "app.bin"], flags].concat(), &[]);
        let run = Command::new(p.0 .0.join("app.bin")).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&run.stdout).replace("\r\n", "\n"), split, "{flags:?}");
    }
    assert_eq!(p.qedc(&["run", "main.qed", "--no-opt"], &[]), split);
    let tests = p.qedc(&["test", "main.qed"], &[]);
    assert!(tests.contains("1 passed"), "{tests}");
}

#[test]
fn an_edit_compiles_only_what_it_changes() {
    let p = Program::new();
    let first = p.qedc(&["run", "main.qed"], &[]);
    let before = p.objects();
    assert_eq!(p.qedc(&["run", "main.qed"], &[]), first);
    assert_eq!(p.objects().len(), before.len());

    p.write("main.qed", &MAIN.replace("shapes.build(3)", "shapes.build(4)"));
    let edited = p.qedc(&["run", "main.qed"], &[]);
    assert_eq!(edited, first.replacen("item3 3", "item4 4", 1));
    assert_eq!(p.objects().len(), before.len() + 1);

    // Short functions are repeated in other units, so a changed one has to
    // reach every place that has it.
    let shapes = SHAPES.replace("return n * 2;", "return n * 4;") + &padding("pad", 24);
    p.write("shapes.qed", &shapes);
    let changed = p.qedc(&["run", "main.qed"], &[]);
    assert_eq!(changed, edited.replacen("true true 42", "true true 84", 1));
}

#[test]
fn builds_without_a_cache_give_the_same_program() {
    let p = Program::new();
    let first = p.qedc(&["run", "main.qed"], &[]);
    // The compiler may read more than the key says while this is set.
    assert_eq!(p.qedc(&["run", "main.qed"], &[("CPLUS_INCLUDE_PATH", "/nowhere")]), first);
    for object in p.objects() {
        fs::remove_file(object).unwrap();
    }
    assert_eq!(p.qedc(&["run", "main.qed"], &[]), first);
    // What a full disk leaves behind.
    for object in p.objects() {
        fs::write(object, "").unwrap();
    }
    assert_eq!(p.qedc(&["run", "main.qed"], &[]), first);
    // A cache directory that cannot exist.
    p.write("file", "");
    let blocked = p.0 .0.join("file/cache");
    assert_eq!(p.qedc(&["run", "main.qed"], &[("QED_CACHE_DIR", blocked.to_str().unwrap())]), first);
}

#[test]
fn the_same_source_gives_the_same_binary() {
    if !cfg!(target_os = "linux") {
        return; // Other linkers write a time or an identifier into the file.
    }
    let p = Program::new();
    p.qedc(&["build", "main.qed", "-o", "a.bin", "--quick"], &[]);
    let cache = p.0 .0.join("cache2");
    p.qedc(&["build", "main.qed", "-o", "b.bin", "--quick"], &[("QED_CACHE_DIR", cache.to_str().unwrap())]);
    assert!(fs::read(p.0 .0.join("a.bin")).unwrap() == fs::read(p.0 .0.join("b.bin")).unwrap());
}

#[test]
fn callbacks_from_c_reach_a_function_of_another_unit() {
    let p = Program::new();
    p.write("main.qed", r#"
import shapes as shapes;
import other as other;
extern fn call_twice(f: fn(int) -> int, n: int) -> int;
fn main() { println(call_twice(shapes.twice, 5), shapes.pad_all() ^ other.far_all()); }
"#);
    p.write("native.c", "long long call_twice(long long (*f)(long long), long long n) { return f(f(n)); }");
    let out = p.qedc(&["run", "main.qed", "native.c"], &[]);
    assert_eq!(out.lines().last().unwrap().split(' ').next(), Some("20"), "{out}");
}

#[test]
fn a_build_compiles_one_text_and_keeps_its_object() {
    let p = Program::new();
    p.qedc(&["build", "main.qed", "-o", "app.bin"], &[]);
    let objects = p.objects().len();
    p.qedc(&["build", "main.qed", "-o", "app.bin"], &[]);
    assert_eq!(p.objects().len(), objects);
    p.qedc(&["build", "main.qed", "-o", "app.bin", "--quick"], &[]);
    assert!(p.objects().len() >= objects + 4);
}

/// A crash can leave half of an object behind. The linker notices, and the
/// build puts it right, also for C files and with one text.
#[test]
fn a_damaged_object_is_compiled_again() {
    let p = Program::new();
    p.write("native.c", "long long third(long long n) { return n / 3; }");
    p.write("main.qed", &(MAIN.replace("println(ages.len", "println(third(9)); println(ages.len") + "extern fn third(n: int) -> int;\n"));
    let whole = &["build", "main.qed", "native.c", "-o", "app.bin"][..];
    let split = &[whole, &["--quick"]].concat()[..];
    let asm = &[whole, &["--backend", "asm"]].concat()[..];
    let mut first = None;
    for args in [whole, split, asm] {
        p.qedc(args, &[]);
        let objects = p.objects();
        let good: Vec<_> = objects.iter().map(|o| fs::read(o).unwrap()).collect();
        for (object, bytes) in objects.iter().zip(&good) {
            fs::write(object, &bytes[..bytes.len() / 2]).unwrap();
        }
        p.qedc(args, &[]);
        let run = Command::new(p.0 .0.join("app.bin")).output().unwrap();
        assert!(run.status.success(), "{args:?}: {run:?}");
        assert_eq!(*first.get_or_insert(run.stdout.clone()), run.stdout, "{args:?}");
        // Every object that this program uses is whole again.
        let mended = objects.iter().zip(&good).filter(|(o, bytes)| fs::read(o).unwrap() == **bytes).count();
        assert!(mended >= 2, "{args:?}: {mended}");
        objects.iter().for_each(|o| fs::remove_file(o).unwrap());
    }
}

/// Objects from the cache do not change what the linker says about a program
/// that is wrong, and it says so once.
#[test]
fn a_real_link_error_is_reported_once() {
    let p = Program::new();
    p.write("main.qed", &(MAIN.replace("println(ages.len", "println(not_there(9)); println(ages.len") + "extern fn not_there(n: int) -> int;\n"));
    for flags in [&[][..], &["--quick"]] {
        let args = [&["build", "main.qed", "-o", "app.bin"], flags].concat();
        let said = || {
            let out = p.output(&args, &[]);
            assert!(!out.status.success());
            let text = String::from_utf8_lossy(&out.stderr).into_owned();
            (text.matches("not_there").count(), text.matches("E0502").count(), text.lines().count())
        };
        let new = said();
        assert!(new.0 > 0 && new.1 == 1, "{new:?}");
        assert_eq!(said(), new, "{flags:?}");
        // Damaged on top of that.
        for object in p.objects() {
            let bytes = fs::read(&object).unwrap();
            fs::write(&object, &bytes[..bytes.len() / 2]).unwrap();
        }
        assert_eq!(said(), new, "{flags:?}");
    }
}

const FAILING: &str = r#"
fn short(n: int) -> int { if n % 3 == 0 { panic("short"); } return n + 1; }
fn index(d: int[], i: int) -> int { return d[i]; }
fn long(n: int, x: float) -> float {
    let (a, b, c, y) = (n, n * 3, n ^ 5, x);
    for i in 0..n { a += b; b ^= c + i; c = c * 7 + a; y = y * 1.5 + (a % 10) as float; }
    println("long", a, b, c);
    println(100 / (b % 3));
    return y;
}
"#;

const ATTEMPTS: &str = r#"
import failing as failing;
import shapes as shapes;
import other as other;
import std.thread { attempt, spawn, new_mutex, parallel_map };

struct Total { sum: int; x: float; }

// What changes before, between and after the jumps stays in registers.
fn around(rounds: int) -> int {
    let (a, b, c, d, e, f, lost) = (1, 2, 3, 4, 5, 6, 0);
    let (x, y, z) = (0.5, 1.25, 3.0);
    let total = Total { sum: 0, x: 1.0 };
    for i in 0..rounds {
        a += b; b ^= i; c += a * 3; x = x + 0.25; y = y * 1.01;
        let n = a + i;
        match attempt(move fn() -> int { return failing.short(n) + failing.short(i + 1); }) {
            Ok(v) => { d += v; total.sum += d; }
            Err(why) => { lost += 1; e += why.len; total.x += x; }
        }
        f = f * 31 + d; z += x;
        if attempt(move fn() -> float { return failing.long(i % 5, 0.5); }).is_err() { lost += 1; c -= f; }
        if attempt(move fn() -> int { return failing.index([1, 2, 3], i % 5); }).is_err() { lost += 1; }
    }
    println(a, b, c, d, e, f, lost);
    println(x, y, z, total.sum, total.x);
    return lost;
}
fn nested(depth: int) -> int {
    let (before, text) = (depth * 7, f"depth {depth}");
    let r = attempt(move fn() -> int {
        if depth == 0 { return failing.short(0); }
        let got = nested(depth - 1);
        if depth % 2 == 0 { return failing.short(3 * depth); }
        return got + failing.short(1);
    });
    println(text, before);
    match r { Ok(v) => { return v; } Err(e) => { return before; } }
}
fn main() {
    println(around(40), nested(6));
    println(spawn(fn() -> int { return around(9) + nested(3); }).join());
    let out = parallel_map(200, [5, 0, 2], fn(d: int[], i: int) -> int {
        let mark = i * 3;
        match attempt(move fn() -> int { return failing.short(mark / 3) * 2; }) { Ok(v) => { return v + mark; } Err(e) => { return mark; } }
    });
    let sum = 0;
    for v in out { sum = sum * 3 + v; }
    println(sum, shapes.pad_all() ^ other.far_all());
    let m = new_mutex(1);
    let n = m.clone();
    println(attempt(move fn() -> int { let g = n.lock(); g.value = failing.short(9); return 1; }).is_err(), m.is_poisoned());
}
"#;

/// The jump out of a failed work crosses functions of several units, and what
/// its caller keeps in registers comes back.
#[test]
fn a_failure_in_another_unit_comes_back_to_its_attempt() {
    let p = Program::new();
    p.write("failing.qed", &(FAILING.to_string() + &padding("fill", 24)));
    p.write("main.qed", &ATTEMPTS.replace("sum, shapes", "sum, failing.fill_all(), shapes"));
    let run = |flags: &[&str]| p.qedc(&[&["run", "main.qed"], flags].concat(), &[]);
    let split = run(&[]);
    assert!(split.ends_with("true true\n"), "{split}");
    assert!(p.objects().len() >= 5, "{:?}", p.objects());
    assert_eq!(run(&["--no-opt"]), split);
    assert_eq!(run(&["--backend", "asm"]), split);
    p.qedc(&["build", "main.qed", "-o", "app.bin"], &[]);
    let whole = Command::new(p.0 .0.join("app.bin")).output().unwrap();
    assert_eq!(String::from_utf8_lossy(&whole.stdout).replace("\r\n", "\n"), split);
}

/// The parts of 0.4 together: units, contained failures on stderr, inline
/// arrays, `u64`, a thread and the runtime of `std/tcp` in one program.
#[test]
fn units_carry_failures_arrays_and_wide_numbers() {
    let p = Program::new();
    let packets = r#"
import std.thread { attempt };
extern struct Row { cells: u64[3]; }
extern struct Packet { kind: u8; data: u8[4]; rows: Row[2]; }
let failed = 0;
fn cell(own p: *Packet, i: int) -> Result<u64, str> {
    return attempt(move fn() -> u64 { println("cell", i); return p.rows[1].cells[i]; });
}
fn count(r: Result<u64, str>) -> str {
    match r { Ok(n) => { return f"{n}"; } Err(why) => { failed += 1; return "failed"; } }
}
"#;
    p.write("packets.qed", &(packets.to_string() + &padding("pack", 24)));
    p.write(
        "main.qed",
        r#"
import packets as packets;
import other as other;
import std.thread { attempt, start };
import std.tcp { listen };
fn packet() -> *packets.Packet {
    let p = new packets.Packet { kind: 7, data: [255; 4], rows: [packets.Row { cells: [18446744073709551615; 3] }; 2] };
    p.rows[1].cells[2] = p.rows[0].cells[0] / 3;
    return p;
}
fn main() {
    println(packets.pack_all() ^ other.far_all());
    println(packets.count(packets.cell(packet(), 2)));
    println(packets.count(packets.cell(packet(), other.seen() + 3)));
    let server = listen("127.0.0.1", 0).unwrap();
    let zero = other.seen() as u64;
    println("failed", packets.failed, server.port() > 0);
    let work = start(move fn() { println(5 / zero); });
    work.join();
}
"#,
    );
    let expected_out = "cell 2\n6148914691236517205\ncell 3\nfailed\nfailed 1 true\n";
    let expected_err = "RUNTIME CONTRACT VIOLATION: precondition 'i >= 0 && i < 3' of 'array.u64[3].get' failed at packets.qed:7\nRUNTIME CONTRACT VIOLATION: division by zero\n";
    let check = |what: &[&str], run: std::process::Output| {
        let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).replace("\r\n", "\n");
        let (out, err) = (text(&run.stdout), text(&run.stderr));
        assert_eq!(run.status.code(), Some(1), "{what:?}: {out}{err}");
        assert!(out.ends_with(expected_out) && err.ends_with(expected_err), "{what:?}: {out}{err}");
    };
    check(&["run"], p.output(&["run", "main.qed"], &[]));
    assert!(p.objects().len() >= 4, "{:?}", p.objects());
    for flags in [&["--quick"][..], &[], &["--backend", "asm"], &["--safe"]] {
        p.qedc(&[&["build", "main.qed", "-o", "app.bin"], flags].concat(), &[]);
        check(flags, Command::new(p.0 .0.join("app.bin")).output().unwrap());
    }
}
