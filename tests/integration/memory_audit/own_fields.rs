//! What two `own` fields hold never overlaps.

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
