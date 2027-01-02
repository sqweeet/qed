use super::*;

#[test]
fn inline_size_must_fit_signed_address_offsets() {
    let dir = TestDir(temp_test_dir("sema_signed_size"));
    let path = dir.0.join("main.qed");
    let mut source = String::from("struct S0 { n: int }\n");
    // S60 is 8 * 2^60 bytes. Check only the type declarations, never
    // instantiate any values or send them to the assembler.
    for i in 1..=60 {
        let prev = i - 1;
        source.push_str(&format!("struct S{i} {{ a: S{prev}, b: S{prev} }}\n"));
    }
    source.push_str("fn main() {}\n");
    fs::write(&path, source).unwrap();
    let err = qed::verify_file(&path, VerifyMode::Strict, true).unwrap_err();
    assert_eq!(err.code, "E0301");
    assert!(err.message.contains("S60") && err.message.contains("size overflows"), "{err}");
}

#[test]
fn nested_generic_enums_keep_specializations_and_full_payload_width() {
    // Two specializations share a display name, and the Pair payload occupies
    // more than one word between the two integer fields of Frame.
    let source = r#"
enum Opt<T> { None, Some(T) }
struct Frame<T> { left: int, item: Opt<T>, right: int }
struct Pair { a: int, b: int }
fn main() {
    let a: Opt<Opt<int> > = Opt.Some(Opt.Some(333));
    let b: Opt<Opt<bool> > = Opt.Some(Opt.Some(true));
    match a {
        Opt.Some(p) => { match p { Opt.Some(n) => { println(n); } Opt.None => { println(0); } } }
        Opt.None => { println(0); }
    }
    match b {
        Opt.Some(p) => { match p { Opt.Some(n) => { println(n); } Opt.None => { println(0); } } }
        Opt.None => { println(0); }
    }
    let point = Pair { a: 33, b: 34 };
    let inner: Opt<Pair> = Opt.Some(point);
    let outer = Frame<Pair> { left: 1, item: inner, right: 7 };
    let tag = outer.item;
    match tag {
        Opt.Some(p) => { println(outer.left, p.a, p.b, outer.right); }
        Opt.None => { println(0); }
    }
}
"#;
    let dir = TestDir(temp_test_dir("sema_payload_width"));
    fs::write(dir.0.join("main.qed"), source).unwrap();
    for enabled in [true, false] {
        let opts = BuildOptions {
            opt: OptConfig { enabled },
            verify_mode: Some(VerifyMode::Strict),
            ..Default::default()
        };
        assert_eq!(
            compile_and_run(&dir.0, "main.qed", opts),
            (0, "333\ntrue\n1 33 34 7\n".into()),
            "opt={enabled}"
        );
    }
}

#[test]
fn inline_cycles_include_enum_payloads_but_stop_at_indirection() {
    let dir = TestDir(temp_test_dir("sema_inline_cycles"));
    let path = dir.0.join("main.qed");
    for source in [
        "struct S { x: E } enum E { None, Some(S) }",
        "struct S<T> { x: E<S<T> > } enum E<T> { None, Some(T) } fn use_s(x: S<int>) {}",
        "enum E { Value(F) } enum F { Value(E) }",
        "struct A { x: B } struct B { x: A }",
    ] {
        fs::write(&path, format!("{source}\nfn main() {{}}")).unwrap();
        let err = qed::verify_file(&path, VerifyMode::Strict, true).unwrap_err();
        assert_eq!(err.code, "E0301", "{err}");
        assert!(err.message.contains("infinite size"), "{err}");
        assert!(err.file.ends_with("main.qed") && err.span.is_some(), "{err}");
    }
    fs::write(&path, r#"
struct Node { x: int, next: *Link }
enum Link { End, To(Node) }
fn main() {}
"#).unwrap();
    qed::verify_file(&path, VerifyMode::Strict, true).unwrap();
}

#[test]
fn struct_fields_must_own_direct_and_nested_enums_requiring_drop() {
    let dir = TestDir(temp_test_dir("sema_owned_payload"));
    let path = dir.0.join("main.qed");
    for field in ["v: Opt<str>", "v: Opt<*int>", "v: Opt<Opt<int[]> >"] {
        let source = format!(
            "enum Opt<T> {{ None, Some(T) }}\nstruct Holder {{\n    {field}\n}}\nfn main() {{}}"
        );
        fs::write(&path, &source).unwrap();
        let err = qed::verify_file(&path, VerifyMode::Strict, true).unwrap_err();
        assert_eq!(err.code, "E0301", "{err}");
        assert!(err.message.contains("holds memory"), "{err}");
        assert_eq!(err.span.unwrap().line, 3);
        assert_eq!(err.hint.as_deref(), Some("write `own v: ...;`"));
        fs::write(&path, source.replace("    v:", "    own v:")).unwrap();
        qed::verify_file(&path, VerifyMode::Strict, true).unwrap();
    }
}

#[test]
fn invalid_types_constructors_and_constants_report_source_errors() {
    let dir = TestDir(temp_test_dir("sema_bad_decls"));
    let path = dir.0.join("main.qed");
    for (source, code, detail) in [
        ("struct X<T> { x:T } struct X<T> { y:T }", "E0300", "duplicate"),
        ("struct X { x:int } enum X { Empty, Id(int) }", "E0300", "duplicate"),
        ("fn id<T>(x:T) {} fn id<U>(y:U) {}", "E0302", "duplicate"),
        ("fn expand<T>() { expand<*T>(); } fn start() { expand<int>(); }", "E0322", "specialization limit"),
        ("struct L<T> { next: *L<*T> } fn f(x: *L<int>) {}", "E0322", "specialization limit"),
        ("enum X<T,T> { Id(T) }", "E0322", "duplicate type parameter"),
        ("enum X { Id(int), Empty = 0 }", "E0300", "duplicate tag"),
        ("enum X { Id(int), Empty } fn f() -> X { return X.Empty(1,2); }", "E0318", "got 2"),
        ("enum X { Id(int) } extern fn f(x: X);", "E0301", "data enum"),
        ("enum X { Id(int) } extern fn f() -> X;", "E0301", "data enum"),
        ("const BAD = 3 / (2 - 2);", "E0320", "zero"),
        ("const BAD = 3 % 0;", "E0320", "zero"),
    ] {
        fs::write(&path, format!("{source}\nfn main() {{}}")).unwrap();
        let err = qed::verify_file(&path, VerifyMode::Strict, true).unwrap_err();
        assert_eq!(err.code, code, "{source}: {err}");
        assert!(err.message.contains(detail), "{source}: {err}");
    }
    fs::write(&path, "enum X {\n    Id(void)\n}\nfn main() {}").unwrap();
    let err = qed::verify_file(&path, VerifyMode::Strict, true).unwrap_err();
    assert_eq!(err.code, "E0301");
    assert_eq!(err.span.unwrap().line, 2);
}

#[test]
fn qualified_enum_names_keep_the_identity_of_their_module() {
    let dir = TestDir(temp_test_dir("sema_module_enum"));
    for name in ["first", "other"] {
        fs::write(dir.0.join(format!("{name}.qed")), "enum Token { Empty, Id(int) }").unwrap();
    }
    let source = r#"
import first;
import other;
fn main() {
    let x: first.Token = first.Token.Id(17);
    match x {
        first.Token.Id(n) => { println(n); }
        first.Token.Empty => { println(0); }
    }
}
"#;
    let path = dir.0.join("main.qed");
    fs::write(&path, source).unwrap();
    assert_eq!(compile_and_run(&dir.0, "main.qed", BuildOptions::default()), (0, "17\n".into()));
    for part in ["Id(17)", "Id(n)", "Empty"] {
        let bad = source.replace(&format!("first.Token.{part}"), &format!("other.Token.{part}"));
        fs::write(&path, bad).unwrap();
        let err = qed::verify_file(&path, VerifyMode::Strict, true).unwrap_err();
        assert_eq!(err.code, "E0301", "{err}");
        assert!(err.message.contains("different module"), "{err}");
    }
}

/// `argument 1 of 'take' expects 'Pair', found 'Pair'` helped nobody.
#[test]
fn types_of_one_name_are_shown_with_their_modules() {
    let dir = TestDir(temp_test_dir("sema_same_names"));
    let module = "struct Pair { a: int; }\nenum Col { A, B }\nstruct Box<T> { v: T; }\nfn take(p: Pair) {}\nfn paint(c: Col) {}\n\
fn open(b: Box<Pair>) {}\nfn each(f: fn(Pair) -> int) {}\n";
    fs::create_dir_all(dir.0.join("sub")).unwrap();
    for name in ["one.qed", "two.qed", "sub/one.qed"] {
        fs::write(dir.0.join(name), module).unwrap();
    }
    let path = dir.0.join("main.qed");
    for (body, expected, found) in [
        ("one.take(two.Pair { a: 1 });", "one.Pair", "two.Pair"),
        ("one.take(three.Pair { a: 1 });", "one.Pair", "sub.one.Pair"),
        ("one.take(Pair { c: 1 });", "one.Pair", "main.Pair"),
        ("one.take(new two.Pair { a: 1 });", "one.Pair", "*two.Pair"),
        ("one.paint(two.Col.A);", "one.Col", "two.Col"),
        ("one.open(one.Box<two.Pair> { v: two.Pair { a: 1 } });", "Box<one.Pair>", "Box<two.Pair>"),
        ("one.each(fn(p: two.Pair) -> int { return 1; });", "fn(one.Pair) -> int", "fn(two.Pair) -> int"),
        ("let v: *Vec<one.Col> = new_vec<two.Col>();", "*Vec<one.Col>", "*Vec<two.Col>"),
        ("let c: closure(one.Pair) -> int = fn(p: two.Pair) -> int { return 1; };", "closure(one.Pair) -> int", "fn(two.Pair) -> int"),
        // One of them alone keeps its short name.
        ("one.take(3);", "Pair", "int"),
        ("one.take(one.Col.A);", "Pair", "Col"),
    ] {
        fs::write(&path, format!("import one;\nimport two;\nimport sub.one as three;\nimport std.vec {{ new_vec, Vec }};\n\
struct Pair {{ c: int; }}\nfn main() {{ {body} }}\n")).unwrap();
        let error = qed::verify_file(&path, VerifyMode::Hybrid, true).expect_err(body);
        assert_eq!(error.code, "E0301", "{error}");
        assert!(error.message.contains(&format!("'{expected}'")) && error.message.contains(&format!("'{found}'")), "{body}\n{error}");
    }
}
