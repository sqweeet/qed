//! `extern struct` between threads, and files, programs and texts in the bodies
//! of parallel loops.
use super::*;

const C: &str = r#"
extern struct Color { r: u8; g: u8; b: u8; a: u8; }
extern struct Pack { at: Color; x: f32; n: int; }
extern struct Leads { b: *Big; n: i32; }
extern struct Raw { p: ptr; n: i32; }
extern struct Name { s: str; n: i32; }
extern struct Deep { l: Raw; n: int; }
extern struct Pair<T> { a: T; b: T; }
fn big() -> *Big { return new Big { name: "a" + "b", n: 1 }; }
"#;

fn refuses(code: &str, bodies: &[&str]) {
    for body in bodies {
        rejects(code, &[&format!("{C}{body}")]);
    }
}

/// Such a struct never owns what its fields point to.
#[test]
fn extern_structs_with_pointers_stay_in_their_thread() {
    refuses("E0420", &[
        r#"fn main() { let b = big(); let v = Leads { b: b, n: 1 as i32 }; let t = start(move fn() { v.b.n = 2; }); b.n = 3; t.join(); }"#,
        r#"fn main() { let b = big(); let v = new Leads { b: b, n: 1 as i32 }; let t = start_with(fn(v: *Leads) { v.b.n = 2; }, v); b.n = 3; t.join(); }"#,
        r#"fn main() { let b = big(); let v = Raw { p: b as ptr, n: 1 as i32 }; let t = start(move fn() { println(v.p == null); }); t.join(); }"#,
        r#"fn main() { let b = big(); let v = Name { s: b.name, n: 1 as i32 }; let c: *Channel<Name> = new_channel(1); c.send(v); b.name = "z" + "y"; }"#,
        r#"fn main() { let b = big(); let v = new Deep { l: Raw { p: b as ptr, n: 1 as i32 }, n: 1 }; let m = new_mutex(v); }"#,
        r#"fn main() { let b = big(); let v: *Vec<Leads> = new_vec(); v.push(Leads { b: b, n: 1 as i32 }); let t = start(move fn() { println(v.len); }); t.join(); }"#,
        r#"fn main() { let b = big(); let v = make Leads[2]; v[0].b = b; let t = start(move fn() { println(v.len); }); t.join(); }"#,
        r#"fn main() { let b = big(); let v = Pair<*Big> { a: b, b: b }; let t = start(move fn() { v.a.n = 1; }); b.n = 3; t.join(); }"#,
        r#"fn main() { let b = big(); let v: Option<Leads> = Option.Some(Leads { b: b, n: 1 as i32 }); let c: *Channel<Option<Leads>> = new_channel(1); c.send(v); }"#,
        r#"fn main() { let b = big(); let r = parallel_map(3, b, fn(b: *Big, i: int) -> Leads => Leads { b: b, n: 1 as i32 }); println(r.len); }"#,
    ]);
    refuses("E0422", &[
        r#"fn main() { let p = new Pack { at: Color { r: 1 as u8, g: 1 as u8, b: 1 as u8, a: 1 as u8 }, x: 1.0 as f32, n: 0 }; parallel_for(9, 0, fn(s: int, i: int) { p.at.r = i as u8; }); }"#,
        r#"fn main() { let v = make Color[8]; parallel_for(8, v, fn(v: Color[], i: int) { if 0 <= i && i < v.len { v[i].r = 1 as u8; } }); }"#,
        r#"fn main() { let b = big(); let v = Leads { b: b, n: 1 as i32 }; parallel_for(8, v, fn(v: Leads, i: int) { v.b.n = i; }); }"#,
    ]);
}

#[test]
fn extern_structs_of_numbers_cross() {
    runs("extern_threads", &format!("{C}{}", r#"fn main() {
    let c = Color { r: 9 as u8, g: 8 as u8, b: 7 as u8, a: 6 as u8 };
    let v = make Color[1000];
    for i in 0..1000 { v[i] = c; }
    let t = spawn(move fn() -> int { let s = c.r as int; for x in v { s += x.a as int; } return s; });
    println(t.join());
    let p = new Pack { at: c, x: 1.5 as f32, n: 4 };
    let r = spawn_with(fn(p: *Pack) -> Pack { p.at.r = 1 as u8; return Pack { at: p.at, x: p.x, n: p.n }; }, p).join();
    println(r);
    let ch: *Channel<Pack> = new_channel(2);
    let to = ch.clone();
    let s = start(move fn() { for i in 0..100 { to.send(Pack { at: Color { r: i as u8, g: 0 as u8, b: 0 as u8, a: 0 as u8 }, x: 0.5 as f32, n: i }); } to.close(); });
    let sum = 0;
    loop { match ch.recv() { Some(p) => { sum += p.n + p.at.r as int; } None => { break; } } }
    s.join();
    let m = new_mutex(Pack { at: c, x: 0.0 as f32, n: 0 });
    let hs = m.clone();
    parallel_for(100, 0, fn(s: int, i: int) { let g = hs.lock(); g.value.n += 1; });
    println(sum, m.lock().value);
    let q = parallel_map(5, 0, fn(s: int, i: int) -> Pair<int> => Pair<int> { a: i, b: i });
    println(q[4]);
}"#), "6009\nPack { at: Color { r: 1, g: 8, b: 7, a: 6 }, x: 1.5, n: 4 }\n\
        9900 Pack { at: Color { r: 9, g: 8, b: 7, a: 6 }, x: 0, n: 100 }\nPair { a: 4, b: 4 }\n");
}

/// A file handle or an `own` copy of a text is not a part of the shared path.
#[test]
fn parallel_loops_read_files_and_copy_texts() {
    runs("parallel_files", r#"
import std.fs;
import std.io;
import std.bytes;
fn main() {
    let v = ["std/option.qed", "std/result.qed", "std/none.qed"];
    let same = parallel_map(30, v, fn(v: str[], k: int) -> bool {
        let i = k % 3;
        if i < 0 || i >= v.len { return false; }
        let all = fs.try_read_file(v[i]).unwrap_or("");
        let size = match bytes.read_file(v[i]) { Ok(d) => d.len, Err(e) => 0 };
        let first = match io.open(v[i]) { Ok(r) => r.next_line().unwrap_or("?"), Err(e) => "" };
        return size == all.len && all.starts_with(first) && (size > 0) == (i < 2) && fs.exists(v[i]) == (i < 2);
    });
    let good = 0;
    for s in same { if s { good += 1; } }
    let named = parallel_map(3, v, fn(v: str[], i: int) -> *Big => new Big { name: if i >= 0 && i < v.len { v[i] } else { "" }, n: i });
    let text = v[1];
    let more = parallel_map(2, 0, fn(s: int, i: int) -> *Big { let b = new Big { name: text, n: i }; b.name = b.name + f"{i}"; return b; });
    println(good, named[2].name, more[1].name, text);
}
"#, "30 std/none.qed std/result.qed1 std/result.qed\n");
    // A plain field keeps leading to the shared text.
    rejects("E0422", &[r#"
fn keep(t: *Text) -> str { return t.t; }
fn main() {
    let v = ["a" + "b"];
    let r = parallel_map(1, v, fn(v: str[], i: int) -> str { let t = new Text { t: v[0] }; return keep(t); });
    println(r.len);
}
"#]);
}
