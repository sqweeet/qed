use super::*;

#[test]
fn test_time_iso_utc_bounds_leap_day_format_and_ownership() {
    let src = r#"import time;

fn main() -> int {
    println(time.iso_utc(0));
    println(time.iso_utc(-1).len);
    println(time.iso_utc(86400));
    println(time.iso_utc(951782400));
    println(time.iso_utc(1709210096));
    println(time.iso_utc(1677628799));
    println(time.iso_utc(1677628800));
    println(time.iso_utc(4107542399));
    println(time.iso_utc(4107542400));
    println(time.iso_utc(253402300799));
    println(time.iso_utc(253402300800).len);
    let a = time.iso_utc(0);
    let b = time.iso_utc(0);
    let e1 = time.iso_utc(-5);
    let e2 = time.iso_utc(253402300800);
    println(a.len, (a as ptr) != (b as ptr), e1.len, e2.len, (e1 as ptr) != (e2 as ptr));
    println(a, b);
    free(a as ptr);
    free(b as ptr);
    free(e1 as ptr);
    free(e2 as ptr);
    return 0;
}
"#;
    let expected = concat!(
        "1970-01-01T00:00:00Z\n",
        "0\n",
        "1970-01-02T00:00:00Z\n",
        "2000-02-29T00:00:00Z\n",
        "2024-02-29T12:34:56Z\n",
        "2023-02-28T23:59:59Z\n",
        "2023-03-01T00:00:00Z\n",
        "2100-02-28T23:59:59Z\n",
        "2100-03-01T00:00:00Z\n",
        "9999-12-31T23:59:59Z\n",
        "0\n",
        "20 true 0 0 true\n",
        "1970-01-01T00:00:00Z 1970-01-01T00:00:00Z\n",
    );
    assert_eq!(run_strict_qed("time_iso", src), expected);
}

#[test]
fn test_time_clocks_sleep_bounds_and_monotonic_pause() {
    let src = r#"import time;

fn main() -> int {
    let s = time.unix();
    let ms = time.unix_ms();
    println(s > 1700000000, ms > 1700000000000, ms / 1000 >= s - 1, ms / 1000 <= s + 1);
    let m0 = time.monotonic_ms();
    let m1 = time.monotonic_ms();
    let m2 = time.monotonic_ms();
    println(m0 >= 0, m1 >= m0, m2 >= m1);
    println(time.sleep_ms(-1), time.sleep_ms(86400001), time.sleep_ms(0));
    let a = time.monotonic_ms();
    let ok = time.sleep_ms(50);
    let b = time.monotonic_ms();
    let d = b - a;
    println(ok, d >= 25, d < 10000, b >= a);
    return 0;
}
"#;
    let expected = concat!(
        "true true true true\n",
        "true true true\n",
        "false false true\n",
        "true true true true\n",
    );
    assert_eq!(run_strict_qed("time_clocks", src), expected);
}
