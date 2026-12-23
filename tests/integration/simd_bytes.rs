use super::*;

fn has_vector_byte_compare(body: &str) -> bool {
    body.lines().any(|line| line.contains("cmeq") && line.contains(".16b"))
}

#[test]
fn wordcount_neon_matches_byte_oracle_across_blocks_and_tails() {
    let entry = Path::new("examples/wordcount/main.qed");
    let dir = TestDir(temp_test_dir("wordcount_simd"));
    let exe = bin_path(&dir.0, "wc");
    let input = dir.0.join("input.bin");
    let opts = BuildOptions {
        verify_mode: Some(VerifyMode::Strict),
        ..Default::default()
    };
    qed::compile_to_binary(entry, &exe, &opts).unwrap();

    let check = |data: &[u8]| {
        fs::write(&input, data).unwrap();
        let out = Command::new(&exe).arg(&input).output().unwrap();
        assert!(out.status.success(), "input length {}: {out:?}", data.len());
        let lines = data.iter().filter(|&&b| b == b'\n').count();
        let words = data.split(|b| b" \t\r\n".contains(b)).filter(|w| !w.is_empty()).count();
        let bytes = data.len();
        let sum = lines + words + bytes;
        assert_eq!(
            String::from_utf8_lossy(&out.stdout).trim(),
            format!("lines: {lines} words: {words} bytes: {bytes} checksum: {sum}"),
        );
    };

    // A word can straddle the start of a vector or the scalar tail. In
    // particular neither NUL nor the high bytes are word separators.
    let pattern = b"\xffQ\tED\r\nA\0b   longer_than_one_vector \x80\x0b\n";
    let mixed: Vec<_> = pattern.iter().copied().cycle().take(257).collect();
    for n in (0..=33).chain(63..=65).chain(127..=129).chain(255..=257) {
        check(&mixed[..n]);
    }
    // Exceed both 8-bit and 16-bit per-lane counters.
    check(&vec![b'\n'; 16 * 65_537]);
    check(&vec![b'x'; 16 * 65_537 + 1]);
    let mut seed = 0x1234_5678_u32;
    let random: Vec<_> = (0..131_087)
        .map(|_| {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            match seed >> 28 {
                0 => b'\n',
                1 => b' ',
                2 => b'\t',
                3 => b'\r',
                _ => (seed >> 8) as u8,
            }
        })
        .collect();
    check(&random);

    for enabled in [true, false] {
        let text = asm(entry, Target::Arm64Macos, enabled);
        let body = function(&text, "__count");
        assert_eq!(has_vector_byte_compare(body), enabled, "{body}");
    }
}

#[test]
fn byte_scan_preserves_last_byte_flag_and_wrapping_counters() {
    let mut calls = String::new();
    let mut expected = String::new();
    for n in [0, 15, 16, 17, 31, 32, 33, 255, 256, 257, 513] {
        for carry in [false, true] {
            calls.push_str(&format!("run({n}, {carry});\n"));
            let mut last = 42;
            let mut hits = i64::MAX;
            let mut starts = 7;
            let mut inside = carry;
            for i in 0..n {
                last = i as u8;
                let matched = last == 0 || last == 255;
                if matched {
                    hits = hits.wrapping_add(1);
                    if !inside {
                        starts += 1;
                    }
                }
                inside = matched;
            }
            expected.push_str(&format!("{hits} {starts} {last} {inside}\n"));
        }
    }
    let source = r#"
fn scan(data: u8[], inside: bool) {
    let last = 42 as u8;
    let hits = 9223372036854775807;
    let starts = 7;
    for i in 0..data.len {
        last = data[i];
        if last == (0 as u8) || last == (255 as u8) {
            hits += 1;
            if !inside { starts += 1; }
            inside = true;
        } else {
            inside = false;
        }
    }
    println(hits, starts, last as int, inside);
}
fn run(n: int, initial: bool) {
    let data = make u8[n];
    for i in 0..n { data[i] = i as u8; }
    scan(data, initial);
}
fn main() -> int {
    @CALLS@
    return 0;
}
"#.replace("@CALLS@", &calls);
    check_modes("byte_scan_carry", &source, &expected);
}

#[test]
fn direct_byte_comparison_needs_a_stable_end_bound() {
    // The range skips three matching bytes and ends with one tail byte.
    // The C-style loop re-reads end, so hits at indices 35 and 40 count too.
    let text = check_modes("byte_scan_bounds", r#"
fn direct(data: u8[]) {
    let hits = 0;
    for i in 3..data.len {
        if data[i] == (97 as u8) { hits += 1; }
    }
    println(hits);
}
fn growing(data: u8[]) {
    let end = 32;
    for (let i = 0; i < end; i += 1) {
        if data[i] == (97 as u8) { end += 1; }
    }
    println(end);
}
fn main() -> int {
    let data = make u8[68];
    for i in 0..32 { data[i] = 97 as u8; }
    data[35] = 97 as u8;
    data[40] = 97 as u8;
    data[66] = 97 as u8;
    data[67] = 97 as u8;
    direct(data);
    growing(data);
    return 0;
}
"#, "33\n66\n");
    let direct = function(&text, "__direct");
    assert!(has_vector_byte_compare(direct), "{direct}");
    let growing = function(&text, "__growing");
    assert!(!has_vector_byte_compare(growing), "{growing}");
}

#[test]
fn byte_scan_with_observable_effects_preserves_order() {
    let text = check_modes("byte_scan_effects", r#"
fn visit(data: u8[]) {
    let hits = 0;
    for i in 0..data.len {
        let b = data[i];
        if b == (255 as u8) {
            hits += 1;
            println(i, hits);
            data[i] = 0 as u8;
        }
    }
    println(hits);
}
fn main() -> int {
    let data = make u8[65];
    data[15] = 255 as u8;
    data[16] = 255 as u8;
    data[64] = 255 as u8;
    visit(data);
    visit(data);
    return 0;
}
"#, "15 1\n16 2\n64 3\n3\n0\n");
    let body = function(&text, "__visit");
    assert!(!has_vector_byte_compare(body), "{body}");
}

#[test]
fn while_scan_preserves_index_and_read_only_guard() {
    let text = check_modes("while_scan", r#"
fn count(a: u8[], enabled: bool) {
    let i = 3;
    let hits = 7;
    while i < a.len
        invariant i >= 0
    {
        if a[i] != (10 as u8) {
            if enabled { hits += 1; }
        }
        i += 1;
    }
    println(i, hits);
}
fn run(n: int) {
    let a = make u8[n];
    for i in 0..a.len { a[i] = i as u8; }
    count(a, true);
    count(a, false);
}
fn main() -> int {
    run(2);
    run(19);
    run(35);
    run(36);
    return 0;
}
"#, "3 7\n3 7\n19 22\n19 7\n35 38\n35 7\n36 39\n36 7\n");
    let body = function(&text, "__count");
    assert!(has_vector_byte_compare(body), "{body}");
}

#[test]
fn seven_byte_literals_cannot_clobber_a_live_float() {
    // Seven constants and their masks occupy v16..v29. Leaf functions
    // may have a live double in the lower half of one of those registers.
    let text = check_modes("scan_registers", r#"
fn weighted(a: u8[], weight: float) -> int {
    let count = 0;
    for i in 0..a.len {
        let b = a[i];
        if b == (1 as u8) || b == (2 as u8) || b == (3 as u8) ||
           b == (4 as u8) || b == (5 as u8) || b == (6 as u8) || b == (7 as u8) {
            count += 1;
        }
    }
    return ((count as float) * weight) as int;
}
fn main() -> int {
    let a = make u8[48];
    for i in 0..a.len { a[i] = i as u8; }
    println(weighted(a, 2.0));
    return 0;
}
"#, "14\n");
    let body = function(&text, "__weighted");
    assert!(!has_vector_byte_compare(body), "{body}");
}
