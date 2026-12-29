//! Strings that go into objects of an `arena` from a block inside it.

use super::{rejected, runs};

const HEAD: &str = r#"
import std/vec { Vec, new_vec };
struct Plain { a: str; n: int; }
struct Owner { own a: str; own next: *Owner; }
fn label(i: int) -> str { if i % 2 == 0 { return "even"; } return f"odd{i}"; }
fn some(i: int) -> str { if i > 5 { return f"big{i}"; } return null; }
"#;

fn good(name: &str, body: &str, expected: &str) {
    runs(name, &format!("{HEAD}{body}"), expected);
}

#[test]
fn an_inner_block_stores_a_built_string() {
    good(
        "arena_words",
        r#"fn f(i: int) {
            arena {
                let w: str[] = ["p", "q", "r"];
                for k in 0..2 { w[k] = label(k + i) + "z"; }
                for k in 0..2 { w[k] = label(k + i); }
                if i > 0 { let s: str = label(i + 2); w[2] = move s; }
                println(w[0], w[1], w[2]);
            }
        }
        fn main() { f(1); f(4); }"#,
        "odd1 even odd3\neven odd5 even\n",
    );
    good(
        "arena_plain_field",
        r#"fn f(i: int) {
            arena {
                let t = new Plain { a: "", n: 0 };
                while t.n < 3 { t.a = label(t.n + i); t.n += 1; }
                println(t.a);
                { let v = new_vec<str>(); v.push(label(i)); t.a = v.pop(); }
                println(t.a);
                let all = make *Plain[2];
                for k in 0..2 { all[k] = new Plain { a: label(k + i), n: k }; }
                println(all[0].a, all[1].a);
            }
        }
        fn main() { f(1); f(3); }"#,
        "odd3\nodd1\nodd1 even\nodd5\nodd3\nodd3 even\n",
    );
    good(
        "arena_own_field",
        r#"fn f(i: int) {
            arena {
                let head: *Owner = null;
                for k in 0..3 { let t = new Owner { a: label(k + i), next: null }; t.next = head; head = t; }
                arena { if i > 0 { head.a = label(i + 6); } }
                let at = head;
                while at != null { print(at.a, ""); at = at.next; }
                println("");
            }
        }
        fn main() { f(1); }"#,
        "odd7 even odd1 \n",
    );
}

#[test]
fn a_null_string_stays_null() {
    good(
        "arena_null",
        r#"fn f(i: int) { arena { let w: str[] = ["p"]; if i > 0 { w[0] = some(i); } println(w[0] == null); } }
        fn main() { f(1); f(6); }"#,
        "true\nfalse\n",
    );
}

#[test]
fn a_borrowed_string_still_needs_its_owner() {
    rejected(
        "arena_borrowed",
        &format!(
            r#"{HEAD}fn main() {{
                arena {{
                    let t = new Plain {{ a: "", n: 0 }};
                    {{ let v = new_vec<str>(); v.push(label(1)); t.a = v.get(0); }}
                    println(t.a);
                }}
            }}"#
        ),
        "E0406",
        &["points to freed memory", "'v'"],
    );
}
