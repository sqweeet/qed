//! `"""` strings with several lines, plain and with values inside.

use super::backend_audit::check_all;
use super::*;

#[test]
fn common_indentation_is_not_part_of_the_text() {
    let source = r##"fn len(s: str) -> int { return s.len; }
fn main() {
    let text = """
        SELECT *
          FROM "users"\t-- tab

        WHERE id = 1

        """;
    println(text); println(text.len);
    let name = "Bob"; let list = [1, 2];
    println(f"""
        <p class="x">
          {name:>6} {list} {{}}
        </p>
        {name + "!"}
        """);
    println("""one""", """""".len, """ a "quoted" word """, """a
      b
    c""");
    println(f"""{name} says "hi" {len(name)}""", """
        x\ny
    """, """
    \"\"\"
    """);
}"##;
    let expected = "SELECT *\n  FROM \"users\"\t-- tab\n\nWHERE id = 1\n\n45\n\
        <p class=\"x\">\n     Bob [1, 2] {}\n</p>\nBob!\n\
        one 0  a \"quoted\" word  a\n  b\nc\nBob says \"hi\" 3     x\ny \"\"\"\n";
    check_all("text_blocks", source, expected);
    // The line ends of the file do not matter.
    check_all("text_blocks_crlf", &source.replace('\n', "\r\n"), expected);
}

#[test]
fn errors_point_into_the_text() {
    for (name, code, body, parts) in [
        ("text_name", "E0309", "    println(f\"\"\"\n        ok\n          then {nme}\n        \"\"\");", ["'nme'", "(main.qed:4:17)"]),
        ("text_open", "E0104", "    let t = \"\"\"\n   abc;", ["unterminated text", "(main.qed:2:13)"]),
        ("text_line", "E0104", "    let t = \"ab\n   abc\";", ["a text of several lines", "(main.qed:2:13)"]),
        ("text_escape", "E0105", "    let t = \"\"\"\n  a \\q\n\"\"\";", ["'\\q'", "(main.qed:2:13)"]),
    ] {
        let dir = TestDir(temp_test_dir(name));
        fs::write(dir.0.join("main.qed"), format!("fn main() {{\n{body}\n}}\n")).unwrap();
        let error = qed::verify_file(&dir.0.join("main.qed"), VerifyMode::Hybrid, true).expect_err(name);
        assert_eq!(error.code, code, "{error}");
        for part in parts {
            assert!(error.to_string().contains(part), "{name}: no {part:?} in\n{error}");
        }
    }
}
