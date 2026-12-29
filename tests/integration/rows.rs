//! `T[][]` owns its rows: making, replacing, moving and copying them.
use super::*;
use backend_audit::check_all;

fn error_of(name: &str, body: &str) -> String {
    let dir = TestDir(temp_test_dir(name));
    let path = dir.0.join("main.qed");
    fs::write(&path, format!("fn main() {{ {body} }}\n")).unwrap();
    qed::compile_to_binary(&path, &bin_path(&dir.0, "app"), &BuildOptions::default()).unwrap_err().to_string()
}

const GRIDS: &str = r#"
import std.vec { Vec, new_vec };
struct Grid { cells: int[][]; }
fn size(what: str, n: int) -> int { println(what, n); return n; }
fn table<T>(n: int) -> T[] { return make T[n]; }
fn renew(g: int[][]) { g[0] = [7, 7]; }
fn first(g: int[][]) -> int[] { return move g[0]; }
fn squares(n: int) -> int[][] {
    let g = make int[n][n];
    for i in 0..n { for j in 0..n { g[i][j] = i * j; } }
    return g;
}
fn main() {
    let g = make int[size("rows", 2)][size("columns", 3)];
    g[1][2] = 7;
    println(g, make int[2][1][2], make float[0][5], make bool[1][1]);
    let late = make int[][3];
    late[1] = [5];
    println(late, late[0].len);
    println(table<int[]>(2), table<int>(2), squares(3));
    let rows = [[1], [2], [3]];
    let kept = move rows[0]; rows[0] = move rows[1]; rows[1] = kept;
    println(rows, rows[1..]);
    let part = rows[..];
    part[0][0] = 9;
    println(rows[0], part[0]);
    renew(rows);
    println(first(rows), rows);
    let one = [1, 2];
    println([one[..], one[..]]);
    let grid = new Grid { cells: [[1], [2]] };
    grid.cells[1] = [4, 5];
    let row = move grid.cells[1];
    println(grid, row);
    let words = [["a" + "b"], ["c"]];
    let list = new_vec<int[][]>();
    list.push([[1], [2]]);
    println(words, list, list.pop());
    let strs = ["x" + "y", "z"];
    let word = move strs[0]; strs[0] = move strs[1]; strs[1] = word;
    println(strs);
    arena { let a = make int[2][2]; a[0] = [5]; let t = move a[0]; a[1] = t; println(a[1]); }
}
"#;

#[test]
fn slices_own_their_rows() {
    let output = "rows 2\ncolumns 3\n[[0, 0, 0], [0, 0, 7]] [[[0, 0]], [[0, 0]]] [] [[false]]\n\
        [[], [5], []] 0\n[[], []] [0, 0] [[0, 0, 0], [0, 1, 2], [0, 2, 4]]\n\
        [[2], [1], [3]] [[1], [3]]\n[2] [9]\n[7, 7] [[], [1], [3]]\n[[1, 2], [1, 2]]\n\
        Grid { cells: [[1], []] } [4, 5]\n[[\"ab\"], [\"c\"]] [[[1], [2]]] [[1], [2]]\n[\"z\", \"xy\"]\n[5]\n";
    check_all("rows", GRIDS, output);
    let dir = TestDir(temp_test_dir("rows_leaks"));
    fs::write(dir.0.join("main.qed"), GRIDS).unwrap();
    let bin = bin_path(&dir.0, "app");
    qed::compile_to_binary(&dir.0.join("main.qed"), &bin, &BuildOptions::default()).unwrap();
    leaks::assert_no_leaks("rows", &bin);
}

#[test]
fn a_row_has_one_owner() {
    for (body, message, hint) in [
        ("let a = [[1], [2]]; a[0] = a[1]; println(a);", "is borrowed from 'a'", "add `[..]` to copy the row"),
        ("let r = [1]; let a = [r, r]; println(a);", "'r' is given away twice", "give it a copy: `r[..]`"),
        ("let a = [[1]]; let r = a[0]; a[0] = [2]; println(r);", "may replace this element of 'a'", "a row with `[..]`"),
        ("let a = [[1]]; let r = a[0]; let t = move a[0]; println(r, t);", "moves a part out of 'a'", ""),
        ("let r = [1]; let a = make int[][1]; a[0] = r; println(a, r);", "use of moved value 'r'", ""),
        ("let a = [1, 2]; let x = move a[0]; println(x);", "'move' takes a local variable", "remove `move`"),
        ("let n = 0 - 1; let a = make int[2][n]; println(a);", "allocation length must be non-negative", ""),
    ] {
        let error = error_of("row_owner", body);
        assert!(error.contains(message) && error.contains(hint), "{body}\n{error}");
    }
}
