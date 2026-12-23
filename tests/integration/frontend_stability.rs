use super::*;
use qed::syntax::{lexer::Lexer, parser::Parser};

#[test]
fn incomplete_programs_and_unicode_diagnostics_have_valid_source_ranges() {
    let sample = r#"struct Pair<T> { x: T, y: T }
fn calc(x: int) -> int {
    /* проба */ let y = [1, 2, x];
    if x > 0 { println(f"☃ {x + y[0]}"); }
    return (x + 3) * 7;
}"#;
    // An editor can stop after any codepoint. Every error span must refer
    // to the input file, even when the lexer is inside an interpolation.
    for end in sample.char_indices().map(|(i, _)| i).chain([sample.len()]) {
        let src = &sample[..end];
        let result = Lexer::new("edit.qed", src).tokenize()
            .and_then(|tokens| Parser::new("edit.qed", src, tokens).parse_module());
        if end == sample.len() {
            result.unwrap();
        } else if let Err(err) = result {
            let span = err.span.unwrap();
            assert!(src.get(span.start..span.end).is_some(), "{err}");
            let line = &src[..span.start];
            assert_eq!(span.line, line.matches('\n').count() + 1, "{err}");
            assert_eq!(span.col, line.rsplit('\n').next().unwrap().chars().count() + 1, "{err}");
        }
    }
    let err = Lexer::new("x", "\t/* мир */ ☃").tokenize().unwrap_err();
    assert!(err.to_string().contains("| \t          ^\n"), "{err}");
    let dir = TestDir(temp_test_dir("frontend_eof"));
    let entry = dir.0.join("main.qed");
    fs::write(&entry, "fn main() {\n // комментарий").unwrap();
    let err = qed::verify_file(&entry, VerifyMode::Hybrid, true).unwrap_err();
    assert_eq!(err.span.unwrap().col, " // комментарий".chars().count() + 1);
}

#[test]
fn interpolation_maps_lexer_parser_and_semantic_errors_to_original_source() {
    let dir = TestDir(temp_test_dir("frontend_interpolation"));
    let entry = dir.0.join("main.qed");
    for (line, code, marker) in [
        (r#"    println(f"Привет\n {{}} {1 + ☃}");"#, "E0100", "☃"),
        (r#"    println(f"🌿 {0x}");"#, "E0107", "0x"),
        (r#"    println(f"こんにちは {2 + }");"#, "E0219", "}"),
        (r#"    println(f"\t {3 + missing}");"#, "E0309", "missing"),
        (r#"    println(f"{f\"{unknown}\"}");"#, "E0309", "unknown"),
    ] {
        let src = format!("fn main() {{\n{line}\n}}");
        fs::write(&entry, &src).unwrap();
        let err = qed::verify_file(&entry, VerifyMode::Hybrid, true).unwrap_err();
        assert_eq!(err.code, code, "{err}");
        let span = err.span.unwrap();
        assert_eq!(err.source_line.as_deref(), Some(line));
        assert_eq!((span.line, span.col), (2, line.split(marker).next().unwrap().chars().count() + 1));
        assert!(src[span.start..].starts_with(marker), "{err}");
        if matches!(code, "E0107" | "E0219") {
            assert!(src[span.end..].starts_with('}'), "{err}");
        }
    }
}

#[test]
fn frontend_preserves_precedence_nested_generics_and_signed_enum_edges() {
    let dir = TestDir(temp_test_dir("frontend_precedence"));
    let entry = dir.0.join("main.qed");
    fs::write(&entry, r#"
struct Boxed<T> { item: T }
fn nested(a: *Boxed<Boxed<int>>) -> int { return a.item.item; }
enum Edge { Low = -0x8000000000000000 }
fn main() -> int {
    println(Edge.Low as int, 20 - 6 - 2, 4 + 6 * 3, 1 << 1 + 2, 4 | 3 & 2);
    println(f"{{{'}'}}} {1 /* } */ + 2}");
    return 0;
}
"#).unwrap();
    for enabled in [true, false] {
        let opts = BuildOptions { opt: OptConfig { enabled }, ..Default::default() };
        let (code, stdout) = compile_and_run(&dir.0, "main.qed", opts);
        assert_eq!(code, 0);
        assert_eq!(stdout, "-9223372036854775808 12 22 8 6\n{125} 3\n");
    }
    let src = "struct S<T> { x: T } fn bad(p: S<int>>) {} fn main() {}";
    fs::write(&entry, src).unwrap();
    let err = qed::verify_file(&entry, VerifyMode::Hybrid, true).unwrap_err();
    assert_eq!(err.code, "E0228");
    assert_eq!(err.span.unwrap().start, src.find(">>").unwrap() + 1);
}

#[test]
fn nesting_limits_cover_iterative_and_recursive_syntax_but_allow_wide_lists() {
    let dir = TestDir(temp_test_dir("frontend_depth"));
    let entry = dir.0.join("main.qed");
    let n = 512;
    for body in [
        format!("let x = {}1{};", "(".repeat(n), ")".repeat(n)),
        format!("let x = {}1;", "-".repeat(n)),
        format!("let x = {}1;", "1+".repeat(n)),
        format!("let x = f{};", ".a".repeat(n)),
        format!("let x = 1{};", " as int".repeat(n)),
        format!("let x: {}int = null;", "*".repeat(n)),
        format!("let x: int{} = null;", "[]".repeat(n)),
        format!("let x: {}int{} = null;", "Boxed<".repeat(n), ">".repeat(n)),
        format!("{}println(1);", "defer ".repeat(n)),
        format!("{}{{}}", "if true {} else ".repeat(n)),
        format!("{}{}", "{".repeat(n), "}".repeat(n)),
    ] {
        fs::write(&entry, format!("fn main() {{ {body} }}")).unwrap();
        let err = qed::verify_file(&entry, VerifyMode::Hybrid, true).unwrap_err();
        assert_eq!(err.code, "E0230", "{err}");
        assert!(err.span.is_some());
    }
    let wide = "1+2,".repeat(1024);
    let expr = "1+".repeat(120);
    fs::write(&entry, format!("fn main() {{ let a = [{wide}]; println({expr}1); }}")).unwrap();
    qed::verify_file(&entry, VerifyMode::Hybrid, true).unwrap();
}

#[test]
fn import_depth_counts_new_modules_and_allows_a_back_edge_at_the_limit() {
    let dir = TestDir(temp_test_dir("frontend_imports"));
    let entry = dir.0.join("main.qed");
    fs::write(&entry, "import dep0; fn main() {}").unwrap();
    for i in 0..256 {
        fs::write(dir.0.join(format!("dep{i}.qed")), format!("import dep{};", i + 1)).unwrap();
    }
    let err = qed::verify_file(&entry, VerifyMode::Hybrid, true).unwrap_err();
    assert_eq!(err.code, "E0254");
    assert_eq!(err.file, "dep254.qed");
    fs::write(dir.0.join("dep254.qed"), "import dep1;").unwrap();
    qed::verify_file(&entry, VerifyMode::Hybrid, true).unwrap();
}
