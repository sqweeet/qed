//! Where C and hardware disagree, every backend gives the QED answer.
use super::*;

#[test]
fn arithmetic_edges_match_on_every_backend() {
    // `k` and `z` are zero at run time and unknown at compile time.
    check_all("arith_edges", r#"
fn main(argc: int, argv: *str) {
    let k = argc - 1; let z = k as float;
    let min = -9223372036854775807 - 1 + k; let max = 9223372036854775807 - k; let m1 = -1 + k;
    if m1 != 0 { println(min / m1, min % m1, 7 / m1, -7 / 2 + k, (-7 + k) % 3); }
    println(max + 1, min - 1, max * 3, -min);
    println((1 + k) << (64 + k), (1 + k) << (65 + k), (1 + k) << (-1 + k), min >> (63 + k), min >> (64 + k), min >> (65 + k));
    let b = (200 + k) as u8; let c = (100 + k) as u8;
    println(b + c, c - b, b * c, ~b, b << ((3 + k) as u8), b >> ((3 + k) as u8), b / ((7 + k) as u8 | (1 as u8)));
    println((300 + k) as u8, (-1 + k) as u8, (b as int) - 300);
    let nan = z / z; let inf = 1.0 / z;
    println(nan as int, inf as int, (-inf) as int, 1e300 as int, (1e300 * (1.0 + z)) as int, (-1e300 * (1.0 + z)) as int, (9.3e18 + z) as int);
    println((300.7 + z) as u8, (-1.5 + z) as u8, (-1.5 + z) as int, nan as u8);
    println(nan == nan, nan != nan, nan < 1.0, nan > 1.0, nan <= 1.0, nan >= 1.0, !(nan < 1.0));
    if nan < 1.0 { println("lt"); } else { println("not lt"); }
    if !(nan < 1.0) { println("ok"); }
    let n = 0; while !(nan >= 1.0) && n < 3 { n += 1; } println(n);
    println(-z, 0.0 - z, inf, -inf);
}
"#, "\
-9223372036854775808 0 -7 -3 -1
-9223372036854775808 9223372036854775807 9223372036854775805 -9223372036854775808
1 2 -9223372036854775808 -1 -9223372036854775808 -4611686018427387904
44 156 32 55 64 25 28
44 255 -100
0 9223372036854775807 -9223372036854775808 9223372036854775807 9223372036854775807 -9223372036854775808 9223372036854775807
44 255 -1 0
false true false false false false true
not lt
ok
3
-0 0 inf -inf
");
}

#[test]
fn names_never_clash_with_c() {
    check_all("c_names", r#"
extern fn malloc(n: int) -> ptr;
extern fn memcpy(d: ptr, s: ptr, n: int) -> ptr;
extern fn strlen(s: str) -> int;
extern "abs" fn abs_as_int(x: i32) -> i32;
struct long { int_: int; double: float; }
fn unsigned(x: int) -> int { return x + 1; }
fn qed_die(double: int, static: int) -> int { let register = double * static; let i64 = register + 1; return i64; }
fn _x2e(x: int) -> int { return x + 2; }
fn main() {
    let p = malloc(8) as *int; p[0] = 77; let q = malloc(8) as *int; memcpy(q as ptr, p as ptr, 8);
    let volatile = new long { int_: 1, double: 2.5 };
    println(q[0], strlen("four"), abs_as_int(-5), qed_die(3, 4), unsigned(1), _x2e(1), volatile.double);
    println("??= \"q\" \\ \t é 日本 \0", "100%d %s");
}
"#, "77 4 5 13 2 3 2.5\n??= \"q\" \\ \t é 日本  100%d %s\n");
}

#[test]
fn an_endless_loop_stays() {
    let dir = TestDir(temp_test_dir("endless"));
    fs::write(dir.0.join("main.qed"), r#"
fn spin(x: int) { while x != 0 { x += 2; } }
fn count(x: int) { for (let i = 1; i != 0; i += 2) { x += i; } }
fn main(argc: int, argv: *str) {
    if argc == 1 { spin(1); } else { count(1); }
    println("terminated");
}
"#).unwrap();
    for (mode, opts) in modes() {
        let bin = bin_path(&dir.0, "endless");
        qed::compile_to_binary(&dir.0.join("main.qed"), &bin, &opts).unwrap();
        for args in [vec![], vec!["x"]] {
            let mut child = Command::new(&bin).args(args).spawn().unwrap();
            std::thread::sleep(std::time::Duration::from_millis(150));
            let running = child.try_wait().unwrap().is_none();
            let _ = child.kill();
            let _ = child.wait();
            assert!(running, "{mode}: the loop was deleted");
        }
    }
}

#[test]
fn unproven_pointers_still_fault_and_keep_their_checks() {
    let dir = TestDir(temp_test_dir("null_deref"));
    fs::write(dir.0.join("main.qed"), r#"
struct P { x: int; y: int; }
fn pick(n: int, p: *P) -> *P { if n == 1 { return null; } return p; }
fn main(argc: int, argv: *str) {
    let own_p = new P { x: 1, y: 2 };
    let p = pick(argc, own_p);
    let x = p.x;
    if p == null { println("null seen"); }
    println(x);
}
"#).unwrap();
    for (mode, opts) in modes() {
        let bin = bin_path(&dir.0, "null_deref");
        qed::compile_to_binary(&dir.0.join("main.qed"), &bin, &opts).unwrap();
        let out = Command::new(&bin).output().unwrap();
        assert!(!out.status.success(), "{mode}: {out:?}");
        // A fault, not a clean exit with an error code.
        #[cfg(unix)]
        assert_eq!(out.status.code(), None, "{mode}: {out:?}");
    }
}

#[test]
fn huge_expressions_and_long_chains_compile() {
    let dir = TestDir(temp_test_dir("huge_text"));
    let sum = (0..240).map(|i| format!("(x ^ {i})")).collect::<Vec<_>>().join(" + ");
    let chain = (0..200).map(|i| format!("if x == {i} {{ return {}; }}", i * 2)).collect::<Vec<_>>().join(" else ");
    fs::write(dir.0.join("main.qed"), format!(
        "fn sum(x: int) -> int {{ return {sum}; }}\nfn chain(x: int) -> int {{ {chain} return -1; }}\n\
         fn main(argc: int, argv: *str) {{ println(sum(argc), chain(argc + 198), chain(argc + 199)); }}\n"
    )).unwrap();
    let expected: i64 = (0..240).map(|i| 1 ^ i).sum();
    for (mode, opts) in modes() {
        let actual = compile_and_run(&dir.0, "main.qed", opts);
        assert_eq!(actual, (0, format!("{expected} 398 -1\n")), "{mode}");
    }
}

#[test]
fn struct_arguments_keep_the_value_they_had() {
    check_all("struct_args", r#"
struct P { x: int; y: int; }
struct B { p: P; n: int; }
fn three(a: P, b: P, k: int) -> int { return a.x * 1000 + a.y * 100 + b.x * 10 + b.y + k; }
fn set(b: *B, v: int) -> int { b.p = P { x: v, y: v }; return 0; }
fn wipe(a: P[]) -> P { if a.len > 0 { a[0] = P { x: 9, y: 9 }; } return P { x: 3, y: 4 }; }
fn sum(a: int, b: int) -> int { return a + b; }
fn main() {
    let b = new B { p: P { x: 1, y: 2 }, n: 0 };
    let ps = [P { x: 5, y: 6 }];
    println(three(b.p, b.p, set(b, 7)), b.p.x);
    println(three(ps[0], wipe(ps), 0), ps[0].x);
    let q = P { x: 1, y: 2 };
    println(three(q, P { x: q.y, y: q.x }, set(b, 8)), b.p.x);
    let f = sum;
    println(f(wipe(ps).x, wipe(ps).y));
}
"#, "1212 7\n5634 9\n1221 8\n7\n");
}

#[test]
fn postconditions_see_struct_results() {
    let source = r#"
struct P { x: int; y: int; }
fn mk(a: int, b: int) -> P ensures result.x * result.x != 144 { return P { x: a * b, y: b }; }
fn main() {
    let p = mk(3, 5);
    println(p.x, p.y);
    println(mk(3, 4).x);
}
"#;
    let dir = TestDir(temp_test_dir("struct_ensures"));
    fs::write(dir.0.join("main.qed"), source).unwrap();
    for (mode, opts) in modes() {
        let (code, out, err) = compile_and_watch(&dir.0, "main.qed", opts);
        assert_ne!(code, 0, "{mode}: {out}");
        assert!(out == "15 5\n" && err.contains("postcondition"), "{mode}: {out}{err}");
        assert!(!out.contains("\n12"), "{mode}: {out}");
    }
}

#[test]
fn tail_calls_with_structs_do_not_grow_the_stack() {
    let source = r#"
struct P { x: int; y: int; }
struct Big { a: int; p: P; f: float; }
enum E { A(int), B(P), C }
fn swap(n: int, a: P, b: P) -> P { if n == 0 { return a; } return swap(n - 1, b, a); }
fn rot(n: int, a: P, b: P) -> P { if n == 0 { return a; } return rot(n - 1, P { x: b.y, y: a.x }, P { x: a.y, y: b.x }); }
fn walk(n: int, b: Big) -> Big {
    if n <= 0 { return b; }
    if n % 3 == 0 { let t = Big { a: b.a + n, p: b.p, f: b.f + 0.5 }; return walk(n - 1, t); }
    return walk(n - 1, Big { a: b.a, p: P { x: b.p.y, y: b.p.x + 1 }, f: b.f });
}
fn en(n: int, e: E) -> E {
    if n == 0 { return e; }
    match e {
        E.A(v) => { return en(n - 1, E.B(P { x: v, y: v + 1 })); }
        E.B(p) => { return en(n - 1, E.A(p.x + p.y)); }
        E.C => { return e; }
    }
}
fn sum(n: int, p: P) -> int { if n == 0 { return p.x; } return n + sum(n - 1, P { x: p.y, y: p.x }); }
fn main() {
    let n = 300000;
    let a = swap(n + 1, P { x: 1, y: 2 }, P { x: 3, y: 4 }); println(a.x, a.y);
    let r = rot(n + 1, P { x: 1, y: 2 }, P { x: 3, y: 4 }); println(r.x, r.y);
    let w = walk(n, Big { a: 0, p: P { x: 5, y: 6 }, f: 0.0 }); println(w.a, w.p.x, w.p.y, w.f);
    match en(20, E.A(1)) { E.A(v) => { println("A", v); } E.B(p) => { println("B", p.x, p.y); } E.C => { println("C"); } }
    println(sum(n, P { x: 7, y: 8 }));
}
"#;
    let expected = "3 4\n4 1\n15000150000 100005 100006 50000\nA 2047\n45000150007\n";
    let dir = TestDir(temp_test_dir("struct_tail"));
    fs::write(dir.0.join("main.qed"), source).unwrap();
    // Without the optimizer every call has a frame, as in C.
    for (mode, opts) in modes().into_iter().filter(|(_, o)| o.opt.enabled) {
        assert_eq!(compile_and_run(&dir.0, "main.qed", opts), (0, expected.into()), "{mode}");
    }
}
