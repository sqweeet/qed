//! `d.c.tag = value;` where the value needs temporaries. The nested struct was
//! saved like one more operand, and the write went into that copy.
//! `tests/targets.py` does the same with random paths and values.
use super::backend_audit::modes;
use super::prover_audit::{proves, verify};
use super::*;

const TYPES: &str = "import std/os;
import std/vec;
struct C { tag: int; low: i16; }
struct D { m: int; c: C; }
struct E { d: D; name: str; }
let g: E = E { d: D { m: 6, c: C { tag: 7, low: 8 } }, name: \"g\" };
let many: D[] = [D { m: 1, c: C { tag: 2, low: 3 } }, D { m: 4, c: C { tag: 5, low: 6 } }];
fn second(s: C[]) -> C { return s[1]; }
fn d_of(n: int) -> D { return D { m: n, c: C { tag: n + 1, low: 5 } }; }
";

const OBJECTS: &str = "    let s = [C { tag: 11, low: 1 }, C { tag: 21, low: 2 }, C { tag: 31, low: 3 }];
    let d = d_of(3); let e = E { d: d_of(9), name: \"e\" }; let a = [d_of(10), d_of(20)];
    let t = (d_of(60), 5, (1, d_of(70))); let p = new D { m: 80, c: C { tag: 81, low: 82 } };
    let q = new E { d: d_of(92), name: \"q\" }; let v = new_vec<D>(); v.push(d_of(94)); v.push(d_of(95));\n";

const TARGETS: [&str; 11] =
    ["d", "e.d", "a[n]", "a[n + 1]", "t.0", "t.2.1", "p", "q.d", "g.d", "many[n + 1]", "v[n]"];

const VALUES: [&str; 10] = [
    "s[0..1][0].tag",
    "s[n..][1].tag % 9",
    "second(s[n + 1..]).tag",
    "f\"{s[n].tag}abc\".len",
    "(e.name + \"xyz\").len",
    "(match n { 0 => s[n..][1].tag, _ => 3 })",
    "(if n == 0 { s[..][2].tag } else { 4 })",
    "[n, s[1].tag][n + 1]",
    "(s[..][n].tag, 1).0",
    "s[0..2][1].tag + d.c.tag * 2",
];

/// Each target gets each value, once directly and once through a variable.
#[test]
fn every_target_takes_every_value() {
    let mut source = TYPES.to_string();
    let mut calls = [String::new(), String::new()];
    for (at, target) in TARGETS.iter().enumerate() {
        for (which, name) in ["direct", "stored"].iter().enumerate() {
            source += &format!("fn {name}{at}(n: int) {{\n{OBJECTS}    g.d = d_of(6); many[1] = d_of(4);\n");
            for (i, value) in VALUES.iter().enumerate() {
                let op = ["=", "+=", "=", "-="][(at + i) % 4];
                source += &match which {
                    0 => format!("    {target}.c.tag {op} {value};\n"),
                    _ => format!("    let x{i} = {value}; {target}.c.tag {op} x{i};\n"),
                };
                source += &format!("    print({target}.c.tag, \"\");\n");
            }
            source += &format!("    {target}.c.low = s[n..][1].low + {at} as i16; {target}.c.low += s[..][n].low;\n");
            source += &format!("    print({target}); {target}.c = s[1..][n]; println({target});\n");
            source += "    println(d, e, a, t.0, t.2.1, p.c, q.d, g, many, v[0], v[1], s);\n}\n";
            calls[which] += &format!("{name}{at}(n); ");
        }
    }
    let [direct, stored] = calls;
    source += &format!("fn main() {{ let n = os.args().len; {direct}println(\"--\"); {stored}}}\n");
    let dir = temp_test_dir("nested_targets");
    fs::write(dir.join("main.qed"), &source).unwrap();
    let mut first = None;
    for (mode, opts) in modes() {
        let (code, out) = compile_and_run(&dir, "main.qed", opts);
        let (direct, stored) = out.split_once("--\n").unwrap_or_else(|| panic!("{mode}: {code} {out}"));
        assert_eq!((code, direct), (0, stored), "{mode}");
        assert_eq!(first.get_or_insert_with(|| out.clone()), &out, "{mode}");
    }
    let _ = fs::remove_dir_all(&dir);
}

/// `--strict` proved this, and the program printed 136.
#[test]
fn a_proven_write_is_there() {
    let source = |claim: &str| format!("struct C {{ tag: int; }}
struct D {{ m: int; c: C; }}
fn main() {{
    let s = [C {{ tag: 1 }}, C {{ tag: 2 }}];
    let d = D {{ m: 1, c: C {{ tag: 136 }} }};
    d.c.tag = s[0..1][0].tag % 2;
    prove({claim});
    println(d.c.tag);
}}\n");
    proves("nested_target_proof", &source("d.c.tag < 2"), "1\n");
    let error = verify(&source("d.c.tag > 2"), VerifyMode::Strict).unwrap_err();
    assert_eq!(error.code, "E0400", "{error}");
}
