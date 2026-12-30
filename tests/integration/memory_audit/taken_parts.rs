//! Parts moved out of an object that borrows something in another field.

use super::{rejected, runs};

const ITEMS: &str = "
    struct Item { own values: *Vec<int>; flags: *Vec<bool>; }
    struct List { own items: *Vec<*Item>; own flags: *Vec<bool>; }
    impl List {
        fn add(self, n: int) {
            let v = new_vec<int>();
            v.push(n);
            self.items.push(new Item { values: v, flags: self.flags });
        }
        fn finish(self) -> *Vec<*Vec<int>> {
            let out = new_vec<*Vec<int>>();
            for i in 0..self.items.len {
                out.push(move self.items[i].values);
                self.items[i].values = new_vec<int>();
            }
            return out;
        }
    }";

#[test]
fn a_part_without_plain_pointers_borrows_nothing() {
    let main = "
        fn run(n: int) -> *Vec<*Vec<int>> {
            let c = new List { items: new_vec<*Item>(), flags: new_vec<bool>() };
            for i in 0..n { c.add(i * 10); }
            return c.finish();
        }
        fn first() -> *Vec<int> {
            let c = new List { items: new_vec<*Item>(), flags: new_vec<bool>() };
            c.add(5);
            let v = move c.items[0].values;
            c.items[0].values = new_vec<int>();
            return v;
        }
        fn main() { println(run(3)[2][0], first()[0]); }";
    runs("taken_part_plain_field", &format!("{ITEMS}{main}"), "20 5\n");
}

/// `shape` declares the part `ty`; `make` fills `x` with a borrow of `SRC`.
fn still_borrows(name: &str, shape: &str, ty: &str, make: &str, read: &str) {
    let head = format!("struct P {{ n: int; }} {shape} struct Box {{ own a: {ty}; own p: *P; }}\n");
    let returned = format!(
        "{head}fn f() -> {ty} {{
             let b = new Box {{ a: null, p: new P {{ n: 1 }} }};
             {}
             b.a = x;
             return move b.a;
         }}
         fn main() {{ let r = f(); println({read}); }}",
        make.replace("SRC", "b.p")
    );
    rejected(&format!("taken_part_{name}_local"), &returned, "E0406", &["'b'"]);
    let freed = format!(
        "{head}fn main() {{
             let p = new P {{ n: 1 }};
             {}
             let b = new Box {{ a: x, p: null }};
             let r = move b.a;
             free(p);
             println({read});
         }}",
        make.replace("SRC", "p")
    );
    rejected(&format!("taken_part_{name}_freed"), &freed, "E0406", &["'p'"]);
}

#[test]
fn a_part_with_a_plain_pointer_still_borrows() {
    still_borrows("node", "struct In { p: *P; }", "*In", "let x = new In { p: SRC };", "r.p.n");
    still_borrows(
        "view",
        "struct V { p: *P; }",
        "*Vec<V>",
        "let x = new_vec<V>(); x.push(V { p: SRC });",
        "r[0].p.n",
    );
    still_borrows(
        "chain",
        "struct N { own next: *N; p: *P; }",
        "*N",
        "let x = new N { next: new N { next: null, p: SRC }, p: null };",
        "r.next.p.n",
    );
    still_borrows(
        "cycle",
        "struct A { own b: *B; } struct B { own a: *A; own c: *C; } struct C { p: *P; }",
        "*A",
        "let x = new A { b: new B { a: null, c: new C { p: SRC } } };",
        "r.b.c.p.n",
    );
}
