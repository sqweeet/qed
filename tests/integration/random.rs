use super::*;

#[test]
fn test_random_range_bounds_and_extremes() {
    let src = r#"import random;

fn main() -> int {
    let min = -9223372036854775807 - 1;
    let max = 9223372036854775807;
    let a = random.range(min, max);
    println(a >= min && a < max);
    println(random.range(min, min + 1) == min);
    println(random.range(max - 1, max) == max - 1);
    println(random.range(-3, -2) == -3, random.range(0, 1) == 0);
    let ok = true;
    let i = 0;
    while i < 64 {
        let v = random.range(-7, 13);
        if v < -7 || v >= 13 { ok = false; }
        i += 1;
    }
    println(ok);
    return 0;
}
"#;
    assert_eq!(
        run_strict_qed("random_range", src),
        "true\ntrue\ntrue\ntrue true\ntrue\n"
    );
}

#[test]
fn test_random_unit_bounds() {
    let src = r#"import random;

fn main() -> int {
    let ok = true;
    let i = 0;
    while i < 256 {
        let u = random.unit();
        if u < 0.0 || u >= 1.0 { ok = false; }
        i += 1;
    }
    println(ok);
    return 0;
}
"#;
    assert_eq!(run_strict_qed("random_unit", src), "true\n");
}

#[test]
fn test_random_choice_safe_types() {
    let src = r#"import random;

fn main() -> int {
    let xs = [10, 20, 30];
    let x = random.choice<int>(xs);
    println(x == 10 || x == 20 || x == 30);
    let one = [42];
    println(random.choice<int>(one) == 42);
    let words = ["re" + "d", "gre" + "en"];
    let w = random.choice<str>(words);
    println(w == "red" || w == "green");
    return 0;
}
"#;
    assert_eq!(run_strict_qed("random_choice", src), "true\ntrue\ntrue\n");
}

#[test]
fn test_random_preconditions_are_enforced() {
    let dir = temp_test_dir("random_preconditions");
    let _cleanup = TestDir(dir.clone());
    fs::write(
        dir.join("range.qed"),
        "import random;\nfn main() -> int { println(random.range(5, 5)); return 0; }\n",
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("range.qed"), VerifyMode::Strict, true)
        .expect_err("range(start, end) must require start < end");
    assert_eq!(err.code, "E0402");

    fs::write(
        dir.join("choice.qed"),
        "import random;\nfn main() -> int {\n    let xs = make int[0];\n    println(random.choice<int>(xs));\n    return 0;\n}\n",
    )
    .unwrap();
    let err = qed::verify_file(&dir.join("choice.qed"), VerifyMode::Strict, true)
        .expect_err("choice must require a non-empty slice");
    assert_eq!(err.code, "E0402");
}

#[test]
fn choice_cannot_outlive_the_borrowed_slice() {
    let dir = TestDir(temp_test_dir("random_borrow"));
    let entry = dir.0.join("main.qed");
    fs::write(&entry, r#"import random;
fn main() {
    let words = ["a", "b"];
    let item = random.choice<str>(words);
    free(words);
    println(item);
}
"#).unwrap();
    let err = qed::verify_file(&entry, VerifyMode::Strict, true).unwrap_err();
    assert_eq!(err.code, "E0406");
}
