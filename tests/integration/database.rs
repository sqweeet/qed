//! The SQL database in `examples/database`, a program of several thousand
//! lines. Its own scripts compare it with sqlite3 and kill it while it writes.

use super::{temp_test_dir, TestDir};
use qed::BuildOptions;
use std::path::Path;
use std::process::{Command, Output};

fn run(command: &mut Command) -> Output {
    let output = command.output().unwrap_or_else(|e| panic!("{command:?}: {e}"));
    let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).into_owned();
    assert!(output.status.success(), "{command:?}\n{}{}", text(&output.stdout), text(&output.stderr));
    output
}

#[test]
fn the_database_answers_and_recovers() {
    let dir = TestDir(temp_test_dir("database"));
    let shell = dir.0.join("qedb");
    let options = BuildOptions { link_flags: vec!["-lm".into()], ..Default::default() };
    qed::compile_to_binary(Path::new("examples/database/src/main.qed"), &shell, &options)
        .unwrap_or_else(|e| panic!("the database must compile: {e}"));

    let file = dir.0.join("shop.db");
    let sql = |text: &str| String::from_utf8(run(Command::new(&shell).arg(&file).arg(text)).stdout).unwrap();
    sql("CREATE TABLE item (id INTEGER PRIMARY KEY, kind TEXT, price REAL);
         CREATE INDEX by_kind ON item (kind);
         INSERT INTO item VALUES (1, 'pen', 1.5), (2, 'ink', 4.0), (3, 'pen', 2.5);
         UPDATE item SET price = price * 2 WHERE kind = 'pen';
         DELETE FROM item WHERE id = 2;");
    // A new process reads what the first one wrote.
    let answer = sql("SELECT kind, count(*), sum(price) FROM item GROUP BY kind ORDER BY kind;");
    assert_eq!(answer.trim(), "pen|2|8.0");

    if Command::new("python3").args(["-c", "import sqlite3"]).output().is_ok_and(|o| o.status.success()) {
        let script = |name: &str, options: &[&str]| {
            let path = Path::new("examples/database/tests").join(name);
            run(Command::new("python3").arg("-B").arg(path).arg(&shell).args(options));
        };
        script("compare.py", &["--rounds", "6", "--statements", "200"]);
        script("crash.py", &["--kills", "6"]);
        script("crash.py", &["--kills", "4", "--damage"]);
    }
}
