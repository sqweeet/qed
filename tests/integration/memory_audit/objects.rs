//! `own a: *A` of a generic struct: one object or an array, and `p[i]` on a
//! pointer to one object.

use super::{rejected, runs_everywhere};

const HEAD: &str = r#"import std/sort { sort_by };
struct World { own name: str; }
struct Pair<A> { own a: *A; }
struct Plain { own a: *World; }
struct Bag<T> { own data: *T; len: int; cap: int; }
fn bag<T>() -> *Bag<T> { return new Bag<T> { data: new T[2], len: 0, cap: 2 }; }
fn eat<T>(own x: T) { }
fn keep<T>(own x: T) -> T { return x; }
impl<T> Bag<T> {
    fn push(self, own x: T) {
        if self.len == self.cap {
            let more = new T[self.cap * 2];
            let old = self.data;
            for i in 0..self.len { more[i] = old[i]; }
            self.data = more;
            self.cap = self.cap * 2;
        }
        self.data[self.len] = x;
        self.len += 1;
    }
    fn pop(self) -> T requires self.len > 0 { self.len -= 1; return keep<T>(self.data[self.len]); }
    fn clear(self) { let data = self.data; for i in 0..self.len { eat<T>(data[i]); } self.len = 0; }
}
fn w(n: int) -> *World { return new World { name: f"w{n}" }; }
fn v(n: int) -> World { return World { name: f"v{n}" }; }
"#;

fn good(name: &str, body: &str, expected: &str) {
    runs_everywhere(name, &format!("{HEAD}{body}"), expected);
}

fn bad(name: &str, body: &str, parts: &[&str]) {
    rejected(name, &format!("{HEAD}{body}"), "E0406", parts);
}

#[test]
fn an_object_of_a_generic_field_dies_with_what_it_owns() {
    good(
        "object_field",
        r#"fn take(own p: *Pair<World>) -> *World { return move p.a; }
        fn main() {
            let p = new Pair<World> { a: w(1) }; p.a = w(2); p.a = p.a; println(p.a.name);
            let q = p.clone(); p.a = null; println(q.a.name);
            let taken = take(q); println(taken.name);
            let deep = new Pair<Pair<World>> { a: new Pair<World> { a: w(3) } };
            deep.a = new Pair<World> { a: w(4) }; println(deep.a.a.name);
            let none = new Pair<World> { a: null }; println(none.a == null);
        }"#,
        "w2\nw2\nw2\nw4\ntrue\n",
    );
    // The arrays of the library are not those of the program.
    good(
        "object_field_and_vec",
        r#"fn main() {
            let list = new_vec<World>(); list.push(v(1)); list.push(v(2)); list[0] = v(3); list[1].name = "x";
            for x in list { println(x.name); }
            let map = new_map<str, World>(); map["a"] = v(4); println(map["a"].name);
            let p = new Pair<World> { a: w(5) }; println(p.a.name);
        }"#,
        "v3\nx\nv4\nw5\n",
    );
}

#[test]
fn a_container_written_by_hand_manages_its_elements() {
    good(
        "object_bag",
        r#"fn main() {
            let b = bag<World>(); for i in 0..5 { b.push(v(i)); }
            let last = b.pop(); println(last.name, b.data[1].name); b.clear(); println(b.len);
        }"#,
        "v4 v1\n0\n",
    );
    // Functions of the program may move elements between plain arrays.
    good(
        "object_arrays",
        r#"fn swap<T>(p: *T, i: int, j: int) { let x = p[i]; p[i] = p[j]; p[j] = x; }
        fn main() {
            let b = bag<World>(); for i in 0..3 { b.push(v(i)); } swap<World>(b.data, 0, 2); println(b.data[0].name); b.clear();
            let rows = make World[40]; for i in 0..40 { rows[i] = v(99 - i); }
            sort_by(rows, fn(x: World, y: World) -> int { return x.name.compare(y.name); }); println(rows[0].name, rows[39].name);
        }"#,
        "v2\nv60 v99\n",
    );
    rejected(
        "object_bag_clone",
        &format!("{HEAD}fn main() {{ let b = bag<World>(); b.push(v(1)); b.push(v(2)); let c = b.clone(); println(c.len); }}"),
        "E0317",
        &["'*Bag<World>' cannot be cloned", "the field 'data'", "does not know its length", "fn clone(self)"],
    );
}

#[test]
fn borrows_of_the_object_end_with_it() {
    let dead = &["points to freed memory"];
    bad("object_set", "fn main() { let p = new Pair<World> { a: w(1) }; let n = p.a.name; p.a = w(2); println(n); }", dead);
    for (name, body) in [
        ("object_index", "let d = w(1); let x = d[0]; d = w(2); println(x.name);"),
        ("object_index_field", "let p = new Plain { a: w(1) }; let x = p.a[0]; p.a = w(2); println(x.name);"),
        ("object_index_text", "let p = new Plain { a: w(1) }; let x = p.a[0].name; p.a.name = \"n\"; println(x);"),
        ("object_index_call", "let d = w(1); let x = first(d); d = w(2); println(x.name);"),
        ("object_index_cell", "let b = bag<World>(); b.push(v(1)); let x = b.data[0]; eat<World>(b.data[0]); println(x.name);"),
    ] {
        bad(name, &format!("fn first(d: *World) -> World {{ return d[0]; }} fn main() {{ {body} }}"), dead);
    }
}

#[test]
fn a_struct_leaves_only_a_buffer_by_index() {
    let copy = &["is only a copy of a struct with another owner"];
    for (name, body) in [
        ("object_taken", "let p = new Plain { a: w(1) }; eat<World>(p.a[0]);"),
        ("object_taken_later", "let p = new Plain { a: w(1) }; let d = p.a; eat<World>(d[0]);"),
        ("object_in_a_list", "let p = new Plain { a: w(1) }; let list = [p.a[0]]; println(list.len);"),
        ("object_stored", "let d = w(1); let x = w(2); d[0] = x[0]; println(d.name, x.name);"),
        ("object_stored_by_call", "let d = w(1); let x = w(2); set(d, x[0]); println(d.name, x.name);"),
        (
            "object_or_buffer",
            "let p = new Plain { a: w(1) }; let b = bag<World>(); let d = b.data; if p.a != null { d = p.a; } eat<World>(d[0]);",
        ),
    ] {
        bad(name, &format!("fn set(d: *World, x: World) {{ d[0] = x; }} fn main() {{ {body} }}"), copy);
    }
}

#[test]
fn a_generic_function_does_not_copy_an_object_over_another_one() {
    let copy = &["is only a copy of a struct with another owner"];
    for (name, func, call) in [
        ("generic_pointer", "fn put<T>(a: *T, b: *T) { a[0] = b[0]; }", "put<World>(a, b);"),
        ("generic_slice", "fn put<T>(a: *T, b: T[]) { a[0] = b[0]; }", "let l = [v(3)]; put<World>(a, l);"),
        ("generic_value", "fn put<T>(a: *T, x: T) { a[0] = x; }", "put<World>(a, b[0]);"),
        ("from_slice", "", "let l = [v(3)]; a[0] = l[0];"),
        ("plain_pointer", "fn put(a: *World, b: *World) { a[0] = b[0]; }", "put(a, b);"),
    ] {
        let main = format!("{func} fn main() {{ let a = w(1); let b = w(2); {call} println(a.name, b.name); }}");
        bad(&format!("object_over_{name}"), &main, copy);
    }
}
