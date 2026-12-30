//! What two `own` fields hold never overlaps, and borrows between the fields of
//! one new object live as long as the object.

use super::{rejected, runs};

const LOOPS: &str = r#"
struct Heap { own gray: *Vec<int>; own live: *Vec<int>; back: *Machine; }
impl Heap {
    fn mark(self, v: int) { self.gray.push(v); }
    fn mark_live(self, v: int) { self.live.push(v); self.mark(v); }
    fn far(self, v: int) { self.back.constants.push(v); }
}
struct Machine { own heap: *Heap; own constants: *Vec<int>; own rows: *Vec<*Vec<int>>; }
fn machine() -> *Machine {
    let rows: *Vec<*Vec<int>> = new_vec();
    rows.push(new_vec());
    rows.push(new_vec());
    let m = new Machine { heap: new Heap { gray: new_vec(), live: new_vec(), back: null }, constants: new_vec(), rows: rows };
    for i in 0..5 { m.constants.push(i); m.rows[0].push(i); }
    return m;
}
"#;

fn refused_loop(name: &str, method: &str) {
    rejected(name, &format!("{LOOPS}{method} fn main() {{ machine(); }}"), "E0410", &["while iterating over it"]);
}

#[test]
fn a_loop_over_one_field_may_change_another() {
    runs(
        "own_fields_loop",
        &format!(
            "{LOOPS}{}",
            r#"impl Machine {
                 fn note(self, v: int) { self.heap.mark_live(v); }
                 fn collect(self) {
                     for v in self.constants { self.heap.mark(v); self.note(v); }
                     for v in self.rows[0] { self.heap.live.push(v); self.constants.push(v); }
                 }
             }
             fn main() {
                 let m = machine();
                 m.collect();
                 println(m.heap.gray.len, m.heap.live.len, m.constants.len);
             }"#
        ),
        "10 10 10\n",
    );
}

#[test]
fn a_loop_must_not_change_its_own_field() {
    refused_loop("own_fields_same", "impl Machine { fn f(self) { for v in self.constants { self.constants.push(v); } } }");
    refused_loop(
        "own_fields_call",
        "impl Machine { fn add(self, v: int) { self.constants.push(v); }
                        fn f(self) { for v in self.constants { self.add(v); } } }",
    );
    // Two elements of one field are not told apart.
    refused_loop(
        "own_fields_rows",
        "impl Machine { fn add(self, v: int) { self.rows[1].push(v); }
                        fn f(self) { for v in self.rows[0] { self.add(v); } } }",
    );
    // A plain pointer in one field may lead back to every other one.
    refused_loop("own_fields_back", "impl Machine { fn f(self) { for v in self.constants { self.heap.far(v); } } }");
    refused_loop(
        "own_fields_replaced",
        "impl Machine { fn f(self) { for v in self.constants { self.constants = new_vec(); self.heap.mark(v); } } }",
    );
}

const GRAPHS: &str = r#"
struct World { own name: str; own ids: *Vec<int>; }
struct Checker { world: *World; k: int; }
struct Session { own world: *World; own checker: *Checker; }
struct Turned { own checker: *Checker; own world: *World; }
fn world(n: int) -> *World { return new World { name: f"w{n}", ids: new_vec() }; }
fn checker(w: *World) -> *Checker { return new Checker { world: w, k: 1 }; }
fn size(c: *Checker) -> int { return c.world.name.len + c.world.ids.len + c.k; }
"#;

fn refused_graph(name: &str, body: &str) {
    rejected(name, &format!("{GRAPHS}{body}"), "E0406", &[]);
}

#[test]
fn an_owner_and_its_borrower_move_into_one_object() {
    runs(
        "own_fields_graph",
        &format!(
            "{GRAPHS}{}",
            r#"fn session(n: int) -> *Session { let w = world(n); let c = checker(w); return new Session { world: w, checker: c }; }
               fn at_once(n: int) -> *Session { let w = world(n); return new Session { world: w, checker: checker(w) }; }
               fn turned(n: int) -> *Turned { let w = world(n); let c = new Checker { world: w, k: 2 }; return new Turned { checker: c, world: w }; }
               fn main() {
                   let s = session(1);
                   s.world.ids.push(4);
                   let all: *Vec<*Session> = new_vec();
                   for i in 0..3 { let w = world(i * 10); let c = checker(w); all.push(new Session { world: w, checker: c }); }
                   let sum = 0;
                   for x in all { sum += size(x.checker); }
                   println(size(s.checker), size(at_once(10).checker), size(turned(1).checker), sum);
               }"#
        ),
        "4 4 4 11\n",
    );
}

#[test]
fn a_borrow_between_fields_ends_with_its_owner() {
    let made = "fn session() -> *Session { let w = world(1); let c = checker(w); return new Session { world: w, checker: c }; }";
    refused_graph("own_fields_replace", &format!("{made} fn main() {{ let s = session(); s.world = world(2); println(size(s.checker)); }}"));
    refused_graph(
        "own_fields_replace_here",
        "fn main() { let w = world(1); let c = checker(w); let s = new Session { world: w, checker: c }; s.world = world(2); println(size(s.checker)); }",
    );
    refused_graph(
        "own_fields_taken",
        "fn f() -> *Checker { let w = world(1); let c = checker(w); let s = new Session { world: w, checker: c }; return move s.checker; }
         fn main() { println(size(f())); }",
    );
    refused_graph(
        "own_fields_stranger",
        "fn f() -> *Session { let x = world(1); let w = world(2); let c = checker(x); return new Session { world: w, checker: c }; }
         fn main() { println(size(f().checker)); }",
    );
}
