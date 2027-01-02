use super::*;

#[test]
fn only_unobservable_bool_buffers_use_byte_accesses() {
    let dir = TestDir(temp_test_dir("private_bool"));
    let entry = dir.0.join("main.qed");
    fs::write(&entry, r#"
fn private_flags(n: int) {
    let bits = make bool[5];
    bits[4] = true;
    bits[1] = true;
    bits[1] = false;
    println(bits.len, bits[1], bits[n]);
}
fn exposed() {
    let bits = make bool[5];
    bits[4] = true;
    let words = bits.ptr as *int;
    println(words[0], words[4], bits[4]);
}
fn varying(b: bool) {
    let bits = make bool[5];
    bits[4] = b;
    println(bits[4]);
}
fn escaped() -> bool[] {
    let bits = make bool[5];
    bits[4] = true;
    return bits;
}
fn main() -> int {
    private_flags(4);
    exposed();
    varying(true);
    let result = escaped();
    println(result[4]);
    return 0;
}
"#).unwrap();
    for (target, load, store) in [
        (Target::Arm64Macos, "ldrb ", "strb "),
        (Target::X86_64Linux, "movzx rax, byte ptr", "mov byte ptr"),
        (Target::X86_64Windows, "movzx rax, byte ptr", "mov byte ptr"),
    ] {
        let text = asm(&entry, target, true);
        let private = function(&text, "__private_flags");
        assert!(private.contains(load) && private.contains(store), "{private}");
        for name in ["__exposed", "__varying", "__escaped"] {
            let body = function(&text, name);
            assert!(!body.contains(store), "{body}");
        }
        let plain = asm(&entry, target, false);
        assert!(!function(&plain, "__private_flags").contains(store));
    }
    for enabled in [true, false] {
        for safe in [false, true] {
            let opts = BuildOptions {
                opt: OptConfig { enabled },
                protect: ProtectConfig { enabled: safe, seed: Some(42) },
                ..Default::default()
            };
            let (code, out) = compile_and_run(&dir.0, "main.qed", opts);
            assert_eq!(code, 0);
            assert_eq!(out, "5 false true\n0 1 true\ntrue\ntrue\n");
        }
    }
}

#[test]
fn private_bool_storage_keeps_runtime_bounds_checks() {
    let dir = TestDir(temp_test_dir("private_bool_oob"));
    fs::write(dir.0.join("main.qed"), r#"
fn set_at(i: int) {
    let bits = make bool[4];
    bits[i] = true;
    println("unreachable");
}
fn main() -> int {
    set_at(4);
    return 0;
}
"#).unwrap();
    let (code, out, err) = compile_and_watch(&dir.0, "main.qed", BuildOptions::default());
    assert_eq!(code, 1);
    assert!(err.contains("array index out of bounds") && !out.contains("unreachable"));
}
