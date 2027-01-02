//! Strings that go into objects of an `arena` from a block inside it.

use super::super::{compile_and_run, temp_test_dir, TestDir};
use super::{rejected, runs, runs_everywhere};
use qed::BuildOptions;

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
fn a_range_of_owning_elements_is_freed() {
    const ROWS: &str = r#"struct Row { own s: str; n: int; }
        enum Tag { No, Text(str) }
        fn row(i: int) -> Row { return Row { s: f"r{i}", n: i }; }
        "#;
    runs_everywhere(
        "arena_ranges",
        &format!(
            r#"{ROWS}fn inner(v: Tag[]) -> Tag[] {{
                arena {{ let w = v[..]; for i in 0..3 {{ let q = w[..]; if i == 1 {{ return q; }} }} }}
                return [];
            }}
            fn main() {{
                let n = 5;
                let v: Option<str>[] = [Option.Some(f"t{{n}}"), Option.None];
                arena {{ let w = v[..]; println(w); let x = v[0..1]; println(x); }}
                let rows = [row(1), row(2)];
                arena {{ let w = rows[..]; for i in 0..3 {{ w[0] = row(i); }} w[1].s = f"n{{n}}"; println(w[0].s, w[1].s); }}
                let deep = [[row(1)], [row(2)]];
                arena {{ let w = deep[..]; w[1] = deep[0][..]; println(w[1][0].s, deep[1][0].s); }}
                println(inner([Tag.Text(f"g{{n}}"), Tag.No]));
            }}"#
        ),
        "[Some(\"t5\"), None]\n[Some(\"t5\")]\nr2 n5\nr1 r2\n[Text(\"g5\"), No]\n",
    );
}

#[test]
fn a_range_may_still_hold_values_of_the_arena() {
    let source = format!(
        r#"{HEAD}struct Row {{ own s: str; n: int; }}
        fn main() {{
            let rows = [Row {{ s: f"r{{1}}", n: 1 }}];
            arena {{
                let w = rows[..];
                w[0] = Row {{ s: f"x{{2}}", n: 2 }};
                let again = w;
                println(w[0].s, again[0].s, rows[0].s);
            }}
        }}"#
    );
    // The first copy of "r1" stays allocated here, see "Known limit" in GUIDE.md.
    let dir = TestDir(temp_test_dir("arena_range_mixed"));
    std::fs::write(dir.0.join("main.qed"), source).unwrap();
    assert_eq!(compile_and_run(&dir.0, "main.qed", BuildOptions::default()), (0, "x2 x2 r1\n".to_string()));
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
