//! Small forms that keep or empty a variable.

use super::{rejected, runs};

#[test]
fn a_variable_assigned_to_itself() {
    runs("assigned_to_itself", "
struct Row { own name: str; }
fn main() { let s = f\"a{1}\"; s = s; let v = [Row { name: f\"b{2}\" }]; v = v; let r = new Row { name: f\"c{3}\" }; r = r; println(s, v[0].name, r.name); }", "a1 b2 c3\n");
    rejected("moved_to_itself", "
struct Row { own name: str; }
fn eat(own r: *Row) { }
fn main() { let r = new Row { name: \"a\" }; eat(move r); r = r; }", "E0405", &["'r'"]);
}
