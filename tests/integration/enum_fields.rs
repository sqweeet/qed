//! Enums that hold memory as fields of objects: `own name: Option<str>`.

use super::*;

const PRELUDE: &str = r#"
import std.vec { Vec, new_vec };
import std.option { Option };
struct N { v: int; own s: str; }
struct User { own name: Option<str>; age: int; own pet: Option<*N>; }
enum Expr { Num(int), Var(str), Add(*Pair), Mul(*Pair) }
struct Pair { own a: Expr; own b: Expr; }
struct L { v: int; own next: Option<*L>; }
enum B { S(str), P(*N) }
struct H { own b: B; }
fn node(v: int) -> *N { return new N { v: v, s: f"n{v}" }; }
fn some(s: str) -> Option<str> { return Option.Some(s + ""); }
fn user() -> *User { return new User { name: some("ann"), age: 3, pet: Option.Some(node(1)) }; }
fn add(own a: Expr, own b: Expr) -> Expr { return Expr.Add(new Pair { a: a, b: b }); }
fn mul(own a: Expr, own b: Expr) -> Expr { return Expr.Mul(new Pair { a: a, b: b }); }
fn show(e: Expr) -> str {
    return match e {
        Expr.Num(n) => f"{n}",
        Expr.Var(s) => s + "",
        Expr.Add(p) => "(" + show(p.a) + "+" + show(p.b) + ")",
        Expr.Mul(p) => show(p.a) + "*" + show(p.b),
    };
}
fn is_zero(e: Expr) -> bool { return match e { Expr.Num(n) => n == 0, _ => false }; }
fn simplify(own e: Expr) -> Expr {
    match move e {
        Expr.Add(p) => {
            p.a = simplify(p.a);
            p.b = simplify(p.b);
            if is_zero(p.a) { return move p.b; }
            return Expr.Add(p);
        }
        Expr.Mul(p) => {
            p.a = simplify(p.a);
            p.b = simplify(p.b);
            return Expr.Mul(p);
        }
        Expr.Num(n) => { return Expr.Num(n); }
        Expr.Var(s) => { return Expr.Var(s); }
    }
}
"#;

#[test]
fn objects_own_enums_with_memory() {
    backend_audit::check_all("enum_fields", &(PRELUDE.to_string() + r#"
fn main() {
    let u = user();
    println(u.name.get_or("?"), u.pet.is_some());
    u.name = some("bob");
    u.name = u.name;
    println(u.name.get_or("?"));
    match u.pet { Option.Some(p) => { println(p.s); } Option.None => { } }
    for i in 0..3 { u.pet = Option.Some(node(i)); }
    let name = move u.name;
    println(name.get_or("?"), u.name.get_or("?"));
    u.name = Option.Some("literal");
    println((move u.name).unwrap_or("?"), u.name.is_some());

    let e = add(Expr.Num(0), mul(Expr.Var("x" + "y"), add(Expr.Num(0), Expr.Num(7))));
    println(show(e));
    e = simplify(e);
    println(show(e));
    let p = new Pair { a: Expr.Var("a" + "1"), b: Expr.Num(2) };
    let t = move p.a;
    p.a = move p.b;
    p.b = t;
    println(show(p.a), show(p.b));
    let all = new_vec<Expr>();
    all.push(e);
    all.push(Expr.Num(4));
    all[1] = add(Expr.Num(1), Expr.Num(2));
    for x in all { print(show(x), ""); }
    println();
}
"#), "ann true\nbob\nn1\nbob ?\nliteral false\n(0+xy*(0+7))\nxy*7\n2 a1\nxy*7 (1+2) \n");
}

#[test]
fn long_enum_chains_are_released_without_recursion() {
    backend_audit::check_all("enum_chain", &(PRELUDE.to_string() + r#"
fn main() {
    let l = new L { v: 0, next: Option.None };
    for i in 1..400000 { l = new L { v: i, next: Option.Some(l) }; }
    println(l.v);
    let e = Expr.Var("a" + "b");
    for i in 0..400000 {
        if i % 3 == 0 { e = add(e, Expr.Var("x" + "y")); }
        else if i % 3 == 1 { e = mul(Expr.Num(i), e); }
        else { e = add(mul(Expr.Var("q" + "w"), Expr.Num(1)), e); }
    }
    println("built");
}
"#), "399999\nbuilt\n");
}

#[test]
fn views_into_enum_fields_end_with_the_field() {
    for (body, text) in [
        ("let u = user(); let w = user(); u.name = w.name;", "write `move w.name` to take the value and leave its empty variant"),
        ("let u = user(); match u.name { Option.Some(s) => { u.name = Option.None; println(s); } _ => { } }", "'s' points to freed memory"),
        ("let u = user(); let n = u.name; u.name = some(\"q\"); println(n.is_some());", "'n' points to freed memory"),
        ("let u = user(); let n = u.name.get_or(\"q\"); free(u); println(n);", "'n' points to freed memory"),
        ("let u = user(); println(u.name.unwrap_or(\"x\"));", "takes ownership"),
        ("let u = user(); let n = some(\"z\"); u.name = n; println(n.is_some());", "use of moved value 'n'"),
        ("let h = new H { b: B.S(\"a\" + \"b\") }; let x = move h.b;", "every variant of 'B' holds memory"),
    ] {
        let dir = TestDir(temp_test_dir("enum_field_errors"));
        fs::write(dir.0.join("main.qed"), format!("{PRELUDE}fn main() {{ {body} }}")).unwrap();
        let err = qed::verify_file(&dir.0.join("main.qed"), VerifyMode::Hybrid, true).expect_err(body);
        assert_eq!(err.code, "E0406", "{body}: {err}");
        assert!(format!("{err}{}", err.hint.clone().unwrap_or_default()).contains(text), "{body}: {err:?}");
    }
}
