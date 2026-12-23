use super::*;

#[test]
fn test_path_components_roots_and_separators() {
    let src = r#"import path;

fn show(p: str) {
    println(path.basename(p) + "|" + path.dirname(p) + "|" + path.ext(p), path.is_absolute(p));
}

fn main() -> int {
    show("");
    show("/");
    show("//");
    show("\\");
    show("C:/");
    show("C:\\");
    show("C://");
    show("C:");
    show("C:foo");
    show("C:/foo");
    show("C:\\foo\\bar");
    show("c:/x");
    show("a");
    show("a/");
    show("a//b///");
    show("/a/b/");
    show("//server//share/");
    show("a.b/c");
    show("a.b/c.d");
    show(".env");
    show("dir/.env");
    show("foo.");
    show("foo.tar.gz");
    show(".foo.txt");
    show("..");
    show(".");
    show("a.b\\c.d");
    show("файл.текст");
    show("папка/файл");
    return 0;
}
"#;

    let expected = concat!(
        "|| false\n",
        "|/| true\n",
        "|//| true\n",
        "|\\| true\n",
        "|C:/| true\n",
        "|C:\\| true\n",
        "|C://| true\n",
        "C:|| false\n",
        "C:foo|| false\n",
        "foo|C:/| true\n",
        "bar|C:\\foo| true\n",
        "x|c:/| true\n",
        "a|| false\n",
        "a|| false\n",
        "b|a| false\n",
        "b|/a| true\n",
        "share|//server| true\n",
        "c|a.b| false\n",
        "c.d|a.b|.d false\n",
        ".env|| false\n",
        ".env|dir| false\n",
        "foo.|| false\n",
        "foo.tar.gz||.gz false\n",
        ".foo.txt||.txt false\n",
        "..|| false\n",
        ".|| false\n",
        "c.d|a.b|.d false\n",
        "файл.текст||.текст false\n",
        "файл|папка| false\n",
    );

    assert_eq!(run_strict_qed("path_components", src), expected);
}

#[test]
fn test_path_join_rules_and_absolute_child() {
    let src = r#"import path;

fn show(base: str, child: str) {
    println("[" + path.join(base, child) + "]");
}

fn main() -> int {
    show("", "");
    show("", "a");
    show("a", "");
    show("a/", "");
    show("/", "a");
    show("//", "a");
    show("/a", "b");
    show("a", "b");
    show("a/", "b");
    show("a//", "b");
    show("a\\b", "c");
    show("a\\", "c");
    show("C:/", "a");
    show("C:\\", "a");
    show("C://", "a");
    show("C:", "a");
    show("C:/a", "D:/b");
    show("C:/a", "C:\\b");
    show("a", "/b");
    show("a", "\\b");
    show("a", "C:/b");
    show("a", "C:\\b");
    show("/", "/a");
    show("C:/", "/a");
    show("a", "C:");
    show("a", "C:foo");
    show("папка", "файл.txt");
    show("a", "b/");
    return 0;
}
"#;

    let expected = concat!(
        "[]\n",
        "[a]\n",
        "[a]\n",
        "[a/]\n",
        "[/a]\n",
        "[//a]\n",
        "[/a/b]\n",
        "[a/b]\n",
        "[a/b]\n",
        "[a//b]\n",
        "[a\\b/c]\n",
        "[a\\c]\n",
        "[C:/a]\n",
        "[C:\\a]\n",
        "[C://a]\n",
        "[C:/a]\n",
        "[D:/b]\n",
        "[C:\\b]\n",
        "[/b]\n",
        "[\\b]\n",
        "[C:/b]\n",
        "[C:\\b]\n",
        "[/a]\n",
        "[/a]\n",
        "[a/C:]\n",
        "[a/C:foo]\n",
        "[папка/файл.txt]\n",
        "[a/b/]\n",
    );

    assert_eq!(run_strict_qed("path_join", src), expected);
}

#[test]
fn test_path_import_forms_and_selective_import() {
    let template = r#"^IMPORT^
fn main() {
    println(path.join("a", "b"), path.basename("/x/y.txt"), path.dirname("/x/y.txt"),
        path.ext("/x/y.txt"), path.is_absolute("/x/y.txt"));
}
"#;
    let expected = "a/b y.txt /x .txt true\n";
    for (i, import) in ["import path;", "import std.path;", "import std/path;"].iter().enumerate() {
        let src = template.replace("^IMPORT^", import);
        assert_eq!(
            run_strict_qed(&format!("path_import_{}", i), &src),
            expected,
            "import form: {}",
            import
        );
    }

    let selective = r#"import path { join, basename, dirname, ext, is_absolute };

fn main() {
    println(join("a", "b"), basename("/x/y.txt"), dirname("/x/y.txt"),
        ext("/x/y.txt"), is_absolute("/x/y.txt"));
}
"#;
    assert_eq!(run_strict_qed("path_selective", selective), expected);
}

#[test]
fn test_path_results_are_owned_and_independent() {
    let src = r#"import path;
import std.str as s;

fn main() -> int {
    let base = s.concat("dir/", "sub");
    let child = s.concat("file", ".rs");
    let j_empty_child = path.join(base, "");
    let j_empty_base = path.join("", child);
    let j_both = path.join(base, child);
    let b = path.basename(base);
    let d = path.dirname(base);
    let e = path.ext(child);
    let empty_b = path.basename("/");
    let empty_d = path.dirname("only");
    let empty_e = path.ext(".env");
    let empty_j = path.join("", "");
    let root_copy = path.dirname("/");

    println(j_empty_child as ptr != base as ptr,
        j_empty_base as ptr != child as ptr,
        j_both as ptr != base as ptr,
        j_both as ptr != child as ptr,
        b as ptr != base as ptr,
        d as ptr != base as ptr,
        e as ptr != child as ptr);

    free(base as ptr);
    free(child as ptr);
    println(j_empty_child, j_empty_base, j_both);
    println("[" + b + "][" + d + "][" + e + "]");
    println("[" + empty_b + "][" + empty_d + "][" + empty_e + "][" + empty_j + "][" + root_copy + "]");

    // All results, including empty ones, are heap-owned and can be freed.
    free(j_empty_child as ptr);
    free(j_empty_base as ptr);
    free(j_both as ptr);
    free(b as ptr);
    free(d as ptr);
    free(e as ptr);
    free(empty_b as ptr);
    free(empty_d as ptr);
    free(empty_e as ptr);
    free(empty_j as ptr);
    free(root_copy as ptr);
    return 0;
}
"#;

    let expected = concat!(
        "true true true true true true true\n",
        "dir/sub file.rs dir/sub/file.rs\n",
        "[sub][dir][.rs]\n",
        "[][][][][/]\n",
    );
    assert_eq!(run_strict_qed("path_ownership", src), expected);
}
