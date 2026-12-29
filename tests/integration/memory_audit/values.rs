//! `Option`, `Result`, containers of pointers, and memory in arenas.

use super::{rejected, runs};

const HEAD: &str = r#"
import std/vec { Vec, new_vec };
import std/map { Map, new_map };
import std/option { Option };
import std/result { Result };
struct User { own name: str; age: int; }
fn user(i: int) -> *User { return new User { name: f"user-{i}", age: i }; }
"#;

fn good(name: &str, body: &str, expected: &str) {
    runs(name, &format!("{HEAD}{body}"), expected);
}

fn bad(name: &str, body: &str, parts: &[&str]) {
    rejected(name, &format!("{HEAD}{body}"), "E0406", parts);
}

#[test]
fn string_payloads_are_owned() {
    good(
        "result_text",
        r#"fn check(n: int) -> Result<int, str> { let msg = "too small"; if n > 100 { msg = f"too big: {n}"; } if n > 0 && n <= 100 { return Result.Ok(n); } return Result.Err(msg); }
         fn again(n: int) -> Result<int, str> { match check(n) { Result.Ok(v) => { return Result.Ok(v + 1); } Result.Err(e) => { return Result.Err(e); } } }
         fn main() { for i in 0..3 { match again(i * 101) { Result.Ok(v) => { println(v); } Result.Err(e) => { println(e); } } } match check(50) { Result.Ok(v) => { println(v); } Result.Err(_) => {} } }"#,
        "too small\ntoo big: 101\ntoo big: 202\n50\n",
    );
    good(
        "payload_of_param_and_field",
        r#"fn wrap(s: str) -> Option<str> { if s.len > 2 { return Option.Some(s); } return Option.None; }
         fn name(u: *User, age: int) -> Option<str> { if u.age == age { return Option.Some(u.name); } return Option.None; }
         fn main() {
             let s = f"value-{1}"; let u = user(5);
             match wrap(s) { Option.Some(x) => { println(x); } Option.None => {} }
             match name(u, 5) { Option.Some(x) => { println(x); } Option.None => {} }
             println(s, u.name);
             let o: Option<str> = Option.None;
             for i in 0..3 { o = Option.Some(f"round-{i}"); }
             match o { Option.Some(x) => { println(x); } Option.None => {} }
         }"#,
        "value-1\nuser-5\nvalue-1 user-5\nround-2\n",
    );
    good(
        "main_returns_from_match",
        r#"fn run(n: int) -> Result<str, int> { if n > 0 { return Result.Ok(f"{n} arguments"); } return Result.Err(n); }
         fn main(argc: int, argv: *str) -> int { match run(argc) { Result.Ok(v) => { println(v); return 0; } Result.Err(e) => { println(f"error {e}"); return 1; } } }"#,
        "1 arguments\n",
    );
}

#[test]
fn pointer_payloads_are_owned_or_borrowed() {
    good(
        "find",
        r#"fn find(v: *Vec<*User>, age: int) -> Option<*User> { for u in v { if u.age == age { return Option.Some(u); } } return Option.None; }
         fn first(v: *Vec<*User>) -> Option<*User> { if v.len > 0 { return Option.Some(v.get(0)); } return Option.None; }
         impl User { fn older(self) { self.age += 1; } }
         fn main() {
             let v = new_vec<*User>(); v.push(user(1)); v.push(user(2));
             for i in 0..2 { match find(v, 2 + i) { Option.Some(u) => { u.older(); println(u.name, u.age); } Option.None => { println("none"); } } }
             match first(v) { Option.Some(u) => { println(u.name); } Option.None => {} }
             println(v.len);
         }"#,
        "user-2 3\nuser-2 4\nuser-1\n2\n",
    );
    good(
        "map_of_pointers",
        r#"fn main() {
             let m = new_map<str, *User>();
             m.insert("a", user(41)); m.insert("a", user(42)); m.insert("b", user(7));
             for i in 0..2 { match m.get("a") { Option.Some(u) => { u.age += 1; println(u.name, u.age); } Option.None => {} } }
             m.remove("b");
             println(m.len);
         }"#,
        "user-42 43\nuser-42 44\n1\n",
    );
    good(
        "new_payload",
        r#"fn mk(i: int) -> Option<*User> { if i > 2 { return Option.None; } let u = user(i); return Option.Some(u); }
         fn get() -> *User { match mk(1) { Option.Some(u) => { return u; } Option.None => { return null; } } }
         fn main() {
             let last: *User = null;
             for i in 0..5 { match mk(i) { Option.Some(u) => { last = move u; } Option.None => { break; } } }
             if last != null { println(last.name); }
             let u = get();
             if u != null { println(u.name); }
         }"#,
        "user-2\nuser-1\n",
    );
    good(
        "early_return_after_push",
        r#"struct Node { id: int; own kids: *Vec<*Node>; }
         fn mk(id: int) -> *Node { return new Node { id: id, kids: new_vec<*Node>() }; }
         fn sub(i: int) -> Result<*Node, int> { if i > 1 { return Result.Err(i); } return Result.Ok(mk(i)); }
         fn build(last: int) -> Result<*Node, int> {
             let n = mk(0);
             match sub(1) { Result.Ok(k) => { n.kids.push(k); } Result.Err(e) => { return Result.Err(e); } }
             match sub(last) { Result.Ok(k) => { n.kids.push(k); } Result.Err(e) => { return Result.Err(e); } }
             return Result.Ok(n);
         }
         fn main() { for i in 1..3 { match build(i) { Result.Ok(n) => { println("kids", n.kids.len); } Result.Err(e) => { println("err", e); } } } }"#,
        "kids 2\nerr 2\n",
    );
}

#[test]
fn enums_inside_enums() {
    let head = r#"enum Item { Nil, Num(float), Text(str), Ref(*User) }
         fn lend(i: int, u: *User) -> Option<Item> { if i == 0 { return Option.Some(Item.Ref(u)); } if i == 1 { return Option.None; } return Option.Some(Item.Text(f"t{i}")); }
         fn tell(v: Item) { match v { Item.Nil => { println("nil"); } Item.Num(x) => { println(x); } Item.Text(t) => { println(t); } Item.Ref(u) => { println(u.name); } } }
         "#;
    good(
        "nested_payloads",
        &format!("{head}{}", r#"fn main() {
             let u = user(7);
             for i in 0..3 {
                 lend(i, u);
                 match lend(i, u) { Option.Some(v) => { tell(v); } Option.None => { println("none"); } }
                 let keep = Item.Nil;
                 let got = lend(i, u);
                 match move got { Option.Some(v) => { keep = move v; } Option.None => {} }
                 tell(keep);
             }
             println(u.age);
         }"#),
        "user-7\nuser-7\nnone\nnil\nt2\nt2\n7\n",
    );
    good(
        "nested_payload_of_a_recursive_call",
        r#"struct Failure { own message: str; at: int; }
         enum Item { Nil, Text(str) }
         fn fail(at: int, own message: str) -> *Failure { return new Failure { message: message, at: at }; }
         fn eval(n: int) -> Result<Item, *Failure> {
             if n == 0 { return Result.Ok(Item.Text(f"t{n}")); }
             if n > 9 { return Result.Err(fail(n, f"big {n}")); }
             let first = eval(n - 1);
             let v: Item = Item.Nil;
             match move first { Result.Ok(got) => { v = move got; } Result.Err(e) => { return Result.Err(e); } }
             if n == 2 { return Result.Err(fail(n, "stop")); }
             return Result.Ok(v);
         }
         fn main() { for i in 1..4 { match eval(i) { Result.Ok(v) => { match v { Item.Text(t) => { println(t); } _ => {} } } Result.Err(e) => { println(e.message, e.at); } } } }"#,
        "t0\nstop 2\nstop 2\n",
    );
}

#[test]
fn payloads_do_not_outlive_their_owner() {
    bad(
        "found_then_cleared",
        r#"fn find(age: int, v: *Vec<*User>) -> Option<*User> { for u in v { if u.age == age { return Option.Some(u); } } return Option.None; }
         fn main() { let v = new_vec<*User>(); v.push(user(1)); let o = find(1, v); v.clear(); match o { Option.Some(u) => { println(u.age); } Option.None => {} } }"#,
        &["points to freed memory", "'v'"],
    );
    bad(
        "map_value_then_cleared",
        "fn main() { let m = new_map<int, *User>(); m.insert(1, user(1)); let o = m.get(1); m.clear(); match o { Option.Some(u) => { println(u.age); } Option.None => {} } }",
        &["points to freed memory", "'m'"],
    );
    bad(
        "payload_of_local",
        "fn mk(i: int) -> Option<*User> { let a = user(i); let b = a; return Option.Some(b); }
         fn main() { match mk(1) { Option.Some(u) => { println(u.age); } Option.None => {} } }",
        &["local 'a'"],
    );
    bad(
        "payload_kept_after_match",
        r#"fn mk(i: int) -> Option<str> { return Option.Some(f"one-{i}"); }
         fn main() { let keep = ""; for i in 0..2 { match mk(i) { Option.Some(s) => { keep = s; } Option.None => {} } } println(keep); }"#,
        &["'keep' points to freed memory"],
    );
    bad(
        "option_replaced",
        r#"fn main() { let o: Option<str> = Option.Some(f"one-{1}"); let p = o; o = Option.Some(f"two-{2}"); match p { Option.Some(s) => { println(s); } Option.None => {} } }"#,
        &["'p' points to freed memory", "'o' got a new value"],
    );
}

#[test]
fn arenas_free_only_their_own_memory() {
    good(
        "arena_values",
        r#"struct Db { own names: *Vec<str>; label: str; }
         struct Node { v: int; own next: *Node; seen: *User; }
         fn main() {
             let u = user(9);
             arena {
                 let o: Option<str> = Option.Some(f"x-{1}");
                 match o { Option.Some(x) => { println(x); } Option.None => {} }
                 let db = new Db { names: new_vec<str>(), label: f"db-{1}" };
                 db.names.push("a"); db.names.push(db.label);
                 println(db.names.len, db.names.get(1));
                 let head: *Node = null;
                 for i in 0..3 { let n = new Node { v: i, next: null, seen: u }; n.next = head; head = n; }
                 while head != null { print(head.v, head.seen.age, ""); head = head.next; }
                 println();
             }
             println(u.name);
         }"#,
        "x-1\n2 db-1\n2 9 1 9 0 9 \nuser-9\n",
    );
    rejected(
        "arena_value_escapes",
        r#"struct View { s: str; n: int; }
         fn main() { let out = View { s: "none", n: 0 }; arena { out = View { s: f"arena-{1}", n: 1 }; } println(out.s); }"#,
        "E0408",
        &["'out'"],
    );
    rejected(
        "arena_value_through_call",
        r#"struct H { name: str; x: int; }
         fn put(h: *H, s: str) { h.name = s; }
         fn main() { let h = new H { name: "none", x: 0 }; arena { put(h, f"arena-{1}"); } println(h.name); }"#,
        "E0408",
        &["outlives the `arena` block"],
    );
    rejected(
        "arena_field_replaced_by_call",
        r#"struct H { own name: str; x: int; }
         impl H { fn rename(self, i: int) { self.name = f"r{i}"; } }
         fn main() { arena { let h = new H { name: f"x{1}", x: 0 }; h.rename(3); println(h.name); } }"#,
        "E0407",
        &["'H.rename'", "'h'"],
    );
}

#[test]
fn objects_in_an_arena_do_not_own_their_fields() {
    let head = r#"struct N { n: int; own next: *N; }
         fn mk(i: int) -> *N { return new N { n: i, next: null }; }
         fn eat(own n: *N) -> int { return n.n; }
         "#;
    good(
        "move_out_of_an_arena_object",
        &format!("{head}fn main() {{ arena {{ let v = new N {{ n: 1, next: mk(2) }}; let w = move v.next; println(w.n, v.next == null); }} }}"),
        "2 true\n",
    );
    bad(
        "give_away_from_an_arena_object",
        &format!("{head}fn main() {{ arena {{ let v = new N {{ n: 1, next: mk(2) }}; println(eat(move v.next)); }} }}"),
        &["cannot be given to 'eat'"],
    );
    for (name, change) in [("maybe_arena_field", "u.next = mk(4);"), ("maybe_arena_move", "let w = move u.next;")] {
        rejected(
            name,
            &format!("{head}fn main() {{ let k = mk(3); arena {{ let u = new N {{ n: 1, next: null }}; if k.n > 2 {{ u = k; }} {change} println(u.n); }} }}"),
            "E0407",
            &["cannot change what 'u' owns", "only some paths"],
        );
    }
    rejected(
        "maybe_arena_strings",
        r#"fn main() { let a = ["a"]; arena { let b = make str[1]; if a.len > 0 { b = a; } let s = f"s{1}"; b[0] = s; println(b[0]); } }"#,
        "E0407",
        &["cannot change what 'b' owns"],
    );
    rejected(
        "free_in_an_arena_object",
        &format!("{HEAD}{head}fn main() {{ arena {{ let v = new N {{ n: 1, next: mk(2) }}; free(v.next); println(v.n); }} }}"),
        "E0407",
        &["cannot free 'v.next'"],
    );
}

#[test]
fn an_owned_enum_gives_its_payload_away() {
    let unwrap = |value: &str| {
        format!(
            "{HEAD}fn unwrap(own r: Option<str>) -> str {{ match {value} {{ Option.Some(t) => {{ return t; }} Option.None => {{ return \"none\"; }} }} }}
         fn main() {{ println(unwrap(Option.Some(f\"a{{1}}\")), unwrap(Option.None)); }}"
        )
    };
    rejected("payload_of_borrowed_enum", &unwrap("r"), "E0406", &["local 'r'", "write `match move r`"]);
    runs("payload_of_moved_enum", &unwrap("move r"), "a1 none\n");
}
