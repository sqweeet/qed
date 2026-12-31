//! Text keys of a map: short ones are compared without reading the copy that
//! the map owns, so every length around the limits has to be right.
use super::*;
use backend_audit::check_all;

/// Every pair of texts that differ in one byte, for all lengths up to 40, with
/// bytes from both halves of the range.
#[test]
fn texts_that_differ_in_one_byte_are_different_keys() {
    check_all("text_keys_bytes", r#"
import std.map;
import std.set;
fn text(n: int, at: int, byte: int) -> str {
    let b = new u8[n + 1];
    for i in 0..n { b[i] = (if i == at { byte } else { 97 + i % 26 }) as u8; }
    return b as str;
}
fn main() {
    let m: *Map<str, int> = new_map();
    let all: *Set<str> = new_set();
    let count = 0;
    for n in 0..=40 {
        m.insert(text(n, -1, 0), count);
        count += 1;
        for at in 0..n {
            for byte in [1, 65, 127, 128, 255] {
                m.insert(text(n, at, byte), count);
                all.insert(text(n, at, byte));
                count += 1;
            }
        }
    }
    println(m.len, count, all.len);
    let wrong = 0;
    let next = 0;
    for n in 0..=40 {
        if m[text(n, -1, 0)] != next { wrong += 1; }
        next += 1;
        for at in 0..n {
            for byte in [1, 65, 127, 128, 255] {
                if m[text(n, at, byte)] != next { wrong += 1; }
                if !all.contains(text(n, at, byte)) { wrong += 1; }
                next += 1;
            }
            if m.contains(text(n, at, 2)) || all.contains(text(n, at, 254)) { wrong += 1; }
        }
    }
    println("wrong", wrong);
}
"#, "4141 4141 4100\nwrong 0\n");
}

/// Growth, removal and closing the gaps against a plain list.
#[test]
fn text_keys_survive_removal_and_growth() {
    check_all("text_keys_removal", r#"
import std.map;
fn key(i: int) -> str {
    if i % 3 == 0 { return f"k{i}"; }
    if i % 3 == 1 { return f"middle-{i}-key"; }
    return f"a much longer key that needs strcmp {i}";
}
fn main() {
    let m: *Map<str, int> = new_map();
    let have = make int[700];
    let seed = 7;
    let wrong = 0;
    let live = 0;
    for round in 0..60000 {
        seed = (seed * 1103515245 + 12345) % 2147483648;
        let i = (seed / 65536) % (if round < 30000 { 700 } else { 90 });
        if seed / 1024 % 5 < 2 {
            m.remove(key(i));
            if have[i] != 0 { live -= 1; }
            have[i] = 0;
        } else {
            m.insert(key(i), round + 1);
            if have[i] == 0 { live += 1; }
            have[i] = round + 1;
        }
        if m.len != live { wrong += 1; }
    }
    let copy = m.clone();
    m.clear();
    for i in 0..700 {
        if m.contains(key(i)) { wrong += 1; }
        if copy.contains(key(i)) != (have[i] != 0) { wrong += 1; }
        if have[i] != 0 && copy[key(i)] != have[i] { wrong += 1; }
    }
    m.insert("again", 5);
    m.insert(key(1), 6);
    println(wrong, copy.len == live, m.len, m["again"], m[key(1)]);
}
"#, "0 true 2 5 6\n");
}

#[test]
fn texts_inside_of_struct_keys_still_work() {
    check_all("text_keys_struct", r#"
import std.map;
struct Name { own first: str; own last: str; }
fn main() {
    let m: *Map<Name, int> = new_map();
    for i in 0..500 { m.insert(Name { first: f"f{i % 20}", last: f"a rather long last name {i / 20}" }, i); }
    let sum = 0;
    for i in 0..500 { sum += m[Name { first: f"f{i % 20}", last: f"a rather long last name {i / 20}" }]; }
    println(m.len, sum, m.contains(Name { first: "f1", last: "" }));
}
"#, "500 124750 false\n");
}

/// `make str[n]` holds null texts. They are the empty text everywhere, so also
/// as a key.
#[test]
fn a_null_text_is_the_empty_key() {
    check_all("text_keys_null", r#"
import std.map;
import std.set;
struct Name { own first: str; n: int; }
fn main() {
    let texts = make str[2];
    let none = texts[0];
    let m: *Map<str, int> = new_map();
    println(m.contains(none), m.remove(none), m.entry(none, 3), m[""]);
    m.insert("", 1);
    println(m.contains(none), m[none], m.len, m.clone().contains(""), map.keys(m).get(0).len);
    m.insert(none, 2);
    for i in 0..50 { m.insert(f"{i}", i); }
    println(m[""], m.len, m.remove(none), m.contains(""), m.len);
    let s: *Set<str> = new_set();
    println(s.contains(none), s.insert(none), s.insert(""), s.contains(""), set.items(s).len);
    let names: *Map<Name, int> = new_map();
    names.insert(Name { first: "", n: 1 }, 5);
    println(names.contains(Name { first: none.clone(), n: 1 }));
}
"#, "false false 0 3\ntrue 1 1 true 0\n2 51 true false 50\nfalse true false true 1\ntrue\n");
}

/// A shift that copies the sign gave `h` and `~h` one hash, so half of all
/// numbers shared theirs with another one.
#[test]
fn numbers_have_different_hashes() {
    check_all("int_key_hashes", r#"
import std.map;
fn main() {
    // Multiplied by the constant of the hash, these give h and ~h.
    let inverse = 1;
    for i in 0..6 { inverse *= 2 - (-7046029254386353131) * inverse; }
    let same = 0;
    for h in 1..1000 {
        if map.hash_int_key(h * inverse) == map.hash_int_key(~h * inverse) { same += 1; }
    }
    println((-7046029254386353131) * inverse, same);
}
"#, "1 0\n");
}
