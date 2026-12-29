//! `m[key]` on a `Map` and containers inside of containers: which element an
//! assignment reaches, and in which order its parts run.

use super::*;

const PRELUDE: &str = r#"
struct P { x: int; y: int; }
impl P { fn go(self, by: int) { self.x += by; } }
struct Row { own city: str; n: int; }
struct Key { k: int; }
fn mk(i: int) -> Row { return Row { city: f"city {i}", n: i }; }
fn points() -> *Map<str, P> { let m: *Map<str, P> = new_map(); m["a"] = P { x: 1, y: 2 }; return m; }
fn say(s: str) -> str { print(s, ""); return s; }
fn num(i: int) -> int { print(i, ""); return i; }
fn grow(m: *Map<str, P>) -> int { for i in 0..100 { m[f"k{i}"] = P { x: i, y: i }; } return 7; }
fn next(k: *Key) -> int { k.k += 1; return 8; }
"#;

fn output(name: &str, body: &str) -> (Option<i32>, String) {
    let dir = TestDir(temp_test_dir(name));
    fs::write(dir.0.join("main.qed"), format!("{PRELUDE}fn main() {{ {body} }}")).unwrap();
    let run = Command::new(env!("CARGO_BIN_EXE_qedc")).arg("run").arg(dir.0.join("main.qed")).output().unwrap();
    let text = String::from_utf8_lossy(&run.stdout) + String::from_utf8_lossy(&run.stderr);
    (run.status.code(), text.replace("\r\n", "\n"))
}

#[track_caller]
fn prints(name: &str, body: &str, expected: &str) {
    assert_eq!(output(name, body), (Some(0), expected.to_string()));
}

#[test]
fn values_of_a_map_are_changed_in_place() {
    prints(
        "map_place",
        r#"let m = points(); m["a"].x = 5; m["a"].x += 2; m["a"].go(3); m["a"].y *= 4; println(m["a"]);
        m["a"].x = grow(m); println(m["a"].x, m.len); m["a"].y += grow(m); println(m["a"].y);
        m[say("a")].x += num(4); m[say("a")].y = num(9); println(m["a"]);
        let r: *Map<int, Row> = new_map(); for i in 0..5 { r[i] = mk(i); }
        r[3].city = "new"; let c = move r[2].city; println(r[3].city, c, r[2].city == null);
        for k, v in r { r[k].n += v.n; } println(r[4].n);"#,
        "P { x: 10, y: 8 }\n7 101\n15\na 4 a 9 P { x: 11, y: 9 }\nnew city 2 true\n8\n",
    );
    let (code, text) = output("map_place_missing", r#"let m = points(); m["b"].x = 5;"#);
    assert_eq!(code, Some(1));
    assert!(text.contains("Map.at: no such key"), "{text}");
}

#[test]
fn a_value_leaves_a_map_with_its_entry() {
    prints(
        "map_take",
        r#"let m: *Map<int, Row> = new_map(); for i in 0..5 { m[i] = mk(i); }
        if let Option.Some(r) = m.take(3) { r.city = r.city + "!"; println(r.city, m.len, m.contains(3)); }
        println(m.take(3).is_none(), m.take(1).unwrap_or(mk(9)).city);
        let n: *Map<str, int> = new_map(); n["a"] = 5; println(n.take("a"), n.take("a"), n.len);"#,
        "city 3! 4 false\ntrue city 1\nSome(5) None 0\n",
    );
}

#[test]
fn containers_inside_of_containers_are_reached_in_place() {
    prints(
        "nested_place",
        r#"let v: *Vec<*Vec<P>> = new_vec(); for i in 0..2 { v.push(new_vec()); v[i].push(P { x: i, y: i }); }
        v[0][0].x = 5; v[0][0].y += 7; v[1][0].go(5); println(v[0][0], v[1][0]);
        let k = new Key { k: 0 }; v[k.k][k.k].x = next(k); println(v[0][0].x, v[1][0].x);
        k.k = 0; v[k.k][0].x += next(k); println(v[0][0].x, v[1][0].x);
        let m: *Map<str, *Map<int, Row>> = new_map(); m["a"] = new_map(); m["a"][3] = mk(3);
        m["a"][3].city = "deep"; m["a"][3].n += 1; println(m["a"][3]);"#,
        "P { x: 5, y: 7 } P { x: 6, y: 1 }\n8 6\n16 6\nRow { city: \"deep\", n: 4 }\n",
    );
}

#[test]
fn an_element_of_a_container_says_how_to_take_it() {
    for (body, hint) in [
        ("let v: *Vec<Row> = new_vec(); v.push(mk(1)); let r = move v[0];", "v.remove(i)"),
        ("let m: *Map<int, Row> = new_map(); m[1] = mk(1); let r = move m[1];", "m.take(key)"),
    ] {
        let (_, text) = output("take_hint", body);
        assert!(text.contains("E0321") && text.contains(hint), "{text}");
    }
}
