use super::*;

#[test]
fn counter_updates_use_the_incoming_flag_and_exact_byte_values() {
    let text = check_modes("counter_updates", r#"
fn count(data: u8[]) {
    let first = 0;
    let second = 0;
    let seen = false;
    for i in 0..data.len {
        let c = data[i];
        if c == (48 as u8) || c == (255 as u8) {
            first += 1;
            seen = true;
        } else {
            if c != (1 as u8) && seen { second += 1; }
            seen = false;
        }
    }
    println(first, second, seen);
}
fn main() -> int {
    let data = make u8[512];
    for i in 0..512 { data[i] = i as u8; }
    count(data);
    count([48 as u8, 1 as u8, 255 as u8, 9 as u8, 255 as u8]);
    return 0;
}
"#, "4 3 true\n3 1 true\n");
    let body = function(&text, "__count");
    assert!(body.contains("ccmp ") && body.contains("cinc "), "{body}");
}

#[test]
fn conditional_counter_fallback_keeps_calls_double_updates_and_key_writes() {
    check_modes("counter_fallback", r#"
fn log(n: int) -> bool {
    println(n);
    return n == 2;
}
fn main() -> int {
    let total = 0;
    let key = 0;
    for i in 0..4 {
        if i == 0 || log(i) { total += 1; }
        if i == 1 { total += 1; total += 1; }
        if key == 0 {
            key += 1;
            if key == 1 { total += 1; }
        }
    }
    println(total, key);
    return 0;
}
"#, "1\n2\n3\n5 1\n");
}
