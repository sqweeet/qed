//! What an object behind a plain pointer owns: every read finds a live value,
//! while a borrow taken earlier ends when the place gets another value.

use super::{rejected, runs};

const HEAD: &str = r#"
enum Kind { Any, List(*Item) }
struct Item { own ty: Kind; own args: *Vec<Kind>; }
struct Decl { own name: str; n: int; }
struct World {
    own decls: *Vec<*Decl>; own kinds: *Vec<Kind>; own rows: str[]; own names: *Map<str, *Decl>; current: *Decl;
}
struct Checker { world: *World; }

fn decl(n: int) -> *Decl { return new Decl { name: f"d{n}", n: n }; }
fn show(d: *Decl) -> int { return d.name.len * 10 + d.n; }
fn weight(k: Kind) -> int { return match k { Kind.Any => 1, Kind.List(i) => 2 + i.args.len }; }
fn world() -> *World {
    let w = new World { decls: new_vec(), kinds: new_vec(), rows: ["a", "b"], names: new_map(), current: null };
    w.decls.push(decl(1));
    w.kinds.push(Kind.Any);
    w.names["x"] = decl(2);
    return w;
}
impl Checker {
    fn decl(self) -> *Decl { return self.world.decls[0]; }
    fn set(self, n: int) { self.world.decls[0] = decl(n); }
}
"#;

fn bad(name: &str, body: &str, parts: &[&str]) {
    rejected(name, &format!("{HEAD}{body}"), "E0406", parts);
}

fn good(name: &str, body: &str, expected: &str) {
    runs(name, &format!("{HEAD}{body}"), expected);
}

#[test]
fn a_place_is_read_again_after_it_was_replaced() {
    good(
        "behind_calls",
        r#"impl Checker {
             fn step(self, n: int) -> int { let before = show(self.decl()); self.set(n); return before; }
             fn twice(self) -> int { return self.step(5) + self.step(6); }
             fn outer(self) -> int { return self.twice() + self.twice(); }
         }
         fn main() { let w = world(); let c = new Checker { world: w }; println(f"{c.outer()} {show(c.decl())} {w.decls.len}"); }"#,
        "97 26 1\n",
    );
    good(
        "behind_checked_index",
        r#"impl Checker {
             fn kind(self, at: int) -> int {
                 let ks = self.world.kinds;
                 if at >= 0 && at < ks.len { return weight(ks[at]); }
                 return 0;
             }
             fn step(self) -> int {
                 let before = self.kind(0);
                 self.world.kinds[0] = Kind.List(new Item { ty: Kind.Any, args: new_vec() });
                 return before;
             }
             fn walk(self, depth: int) -> int {
                 let sum = 0;
                 for i in 0..2 { sum += self.step(); if depth > 0 { sum += self.walk(depth - 1); } }
                 return sum;
             }
         }
         fn main() { let w = world(); let c = new Checker { world: w }; println(f"{c.walk(3)} {w.kinds.len}"); }"#,
        "59 1\n",
    );
    good(
        "behind_slices_and_maps",
        r#"impl Checker {
             fn read(self) -> int { return self.world.rows[0].len + show(self.world.names["x"]); }
             fn write(self) { self.world.rows[0] = f"row {self.world.decls.len}"; self.world.names["x"] = decl(7); }
             fn both(self) -> int { let n = self.read(); self.write(); return n; }
             fn outer(self) -> int { let sum = 0; for i in 0..3 { sum += self.both(); } return sum; }
         }
         fn main() { let w = world(); let c = new Checker { world: w }; println(f"{c.outer()} {w.rows.len}"); }"#,
        "87 2\n",
    );
}

#[test]
fn an_earlier_borrow_ends_with_the_old_value() {
    let main = r#"fn main() { let w = world(); let c = new Checker { world: w }; println(f"{c.bad()}"); }"#;
    let method = |body: &str| format!("impl Checker {{ fn bad(self) -> int {{ {body} }} }} {main}");
    let freed = &["points to freed memory", "may release this part of 'self'"];
    bad("behind_local", &method("let d = self.decl(); self.set(2); return d.n;"), freed);
    bad("behind_direct", &method("let d = self.world.decls[0]; self.set(2); return show(d);"), freed);
    bad(
        "behind_checked",
        &method("let ds = self.world.decls; if ds.len == 0 { return 0; } let d = ds[0]; self.set(2); return d.n;"),
        freed,
    );
    bad(
        "behind_enum",
        &method("let k = self.world.kinds[0]; self.world.kinds[0] = Kind.Any; return weight(k);"),
        &["points to freed memory"],
    );
    bad(
        "behind_row",
        &method("let r = self.world.rows[0]; self.world.rows = [\"q\"]; return r.len;"),
        &["points to freed memory"],
    );
    bad(
        "behind_loop",
        &method("let d = self.decl(); let sum = 0; for i in 0..3 { sum += d.n; self.set(i); } return sum;"),
        freed,
    );
}

#[test]
fn two_ways_to_the_same_object() {
    bad(
        "behind_two_ways",
        r#"fn mix(c: *Checker, w: *World) -> int { let d = c.decl(); w.decls[0] = decl(3); return d.n; }
           fn main() { let w = world(); let c = new Checker { world: w }; println(f"{mix(c, w)}"); }"#,
        &["'mix' may release 'c' and use it after that", "belongs to 'w'"],
    );
    good(
        "behind_two_ways_read_again",
        r#"fn mix(c: *Checker, w: *World) -> int { let n = c.decl().n; w.decls[0] = decl(3); return n + c.decl().n; }
           fn main() { let w = world(); let c = new Checker { world: w }; println(f"{mix(c, w)} {w.decls.len}"); }"#,
        "4 1\n",
    );
}

/// `current` is a plain pointer to something that `decls` owns.
#[test]
fn a_plain_field_behind_a_plain_pointer_may_dangle() {
    bad(
        "behind_plain_field",
        r#"impl Checker {
             fn now(self) -> *Decl { return self.world.current; }
             fn bad(self) -> int { self.set(4); return show(self.now()); }
             fn outer(self) -> int { return self.bad(); }
         }
         fn main() { let w = world(); w.current = w.decls[0]; let c = new Checker { world: w }; println(f"{c.outer()}"); }"#,
        &["may release 'self' and use it after that"],
    );
}
