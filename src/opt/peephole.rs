use crate::backend::Target;

/// Target-aware peephole pass on generated assembly:
/// eliminates redundant stack push/pop roundtrips, redundant moves,
/// consecutive store-then-load pairs, and jump-to-next-label branches.
pub fn peephole_asm(asm: String, target: Target) -> String {
    match target {
        Target::Arm64Macos => peephole_arm64(asm),
        Target::X86_64Linux | Target::X86_64Windows => peephole_x86_64(asm),
    }
}

fn peephole_arm64(asm: String) -> String {
    let lines: Vec<&str> = asm.lines().collect();
    let mut out: Vec<String> = Vec::with_capacity(lines.len());
    let mut i = 0;

    while i < lines.len() {
        let cur = lines[i].trim();

        // Pattern 1: `str x0, [sp, #-16]!` immediately followed by `ldr xN, [sp], #16`
        if cur == "str x0, [sp, #-16]!" && i + 1 < lines.len() {
            let next = lines[i + 1].trim();
            if next == "ldr x0, [sp], #16" {
                i += 2;
                continue;
            }
            if let Some(reg) = next
                .strip_prefix("ldr ")
                .and_then(|s| s.strip_suffix(", [sp], #16"))
            {
                if reg.starts_with('x') {
                    out.push(format!("    mov {}, x0", reg));
                    i += 2;
                    continue;
                }
            }
        }

        // Pattern 2: `str d0, [sp, #-16]!` immediately followed by `ldr dN, [sp], #16`
        if cur == "str d0, [sp, #-16]!" && i + 1 < lines.len() {
            let next = lines[i + 1].trim();
            if next == "ldr d0, [sp], #16" {
                i += 2;
                continue;
            }
            if let Some(reg) = next
                .strip_prefix("ldr ")
                .and_then(|s| s.strip_suffix(", [sp], #16"))
            {
                if reg.starts_with('d') {
                    out.push(format!("    fmov {}, d0", reg));
                    i += 2;
                    continue;
                }
            }
        }

        // Pattern 3: self-move `mov r, r` / `fmov d, d`, but not `mov w0, w0`,
        // which clears the upper half of x0
        if let Some(rest) = cur.strip_prefix("mov ").or_else(|| cur.strip_prefix("fmov ")) {
            if let Some((a, b)) = rest.split_once(", ") {
                if a == b && !a.starts_with('w') {
                    i += 1;
                    continue;
                }
            }
        }

        // Pattern 4: `<op> x0, ...` immediately followed by `mov xR, x0` -> `<op> xR, ...`
        // (only when xR is a local register and the op writes x0 cleanly)
        if i + 1 < lines.len() {
            let next = lines[i + 1].trim();
            if let Some(dst) = next
                .strip_prefix("mov ")
                .and_then(|s| s.strip_suffix(", x0"))
            {
                if dst.starts_with('x') && dst != "x0" && dst != "sp" {
                    let rewritable = cur.starts_with("add x0, ")
                        || cur.starts_with("sub x0, ")
                        || cur.starts_with("mul x0, ")
                        || cur.starts_with("and x0, ")
                        || cur.starts_with("orr x0, ")
                        || cur.starts_with("eor x0, ")
                        || cur.starts_with("lsl x0, ")
                        || cur.starts_with("asr x0, ")
                        || cur.starts_with("lsr x0, ")
                        || cur.starts_with("ldr x0, ")
                        || cur.starts_with("ldrb w0, ")
                        || cur.starts_with("movz x0, ")
                        || cur.starts_with("movn x0, ");
                    if rewritable && !cur.starts_with("ldrb ") {
                        if let Some((op, args)) = cur.split_once(" x0, ") {
                            // Make sure the instruction AFTER `mov dst, x0` does NOT read `x0`
                            let x0_dead = i + 2 >= lines.len() || {
                                let after = lines[i + 2].trim();
                                after.ends_with(':')
                                    || after.starts_with("b ")
                                    || after.starts_with("cmp ") && !after.contains("x0")
                                    || after.starts_with("mov x0,")
                                    || after.starts_with("movz x0,")
                                    || after.starts_with("ldr x0,")
                                    || after.starts_with("add x0,") && !after.ends_with("x0")
                                    || after.starts_with("sub x0,") && !after.ends_with("x0")
                            };
                            if x0_dead {
                                out.push(format!("    {} {}, {}", op, dst, args));
                                i += 2;
                                continue;
                            }
                        }
                    }
                }
            }
        }

        // Pattern 5: `stur x0, [x29, #OFF]` or `str x0, [x29, #OFF]` immediately followed by reload into x0
        if let Some(rest) = cur.strip_prefix("stur x0, ") {
            if i + 1 < lines.len() && lines[i + 1].trim() == format!("ldur x0, {}", rest) {
                out.push(lines[i].to_string());
                i += 2;
                continue;
            }
        }
        if let Some(rest) = cur.strip_prefix("str x0, [x29, ") {
            if i + 1 < lines.len() && lines[i + 1].trim() == format!("ldr x0, [x29, {}", rest) {
                out.push(lines[i].to_string());
                i += 2;
                continue;
            }
        }

        // Pattern 6: `mov R, x0` immediately followed by `mov x0, R`
        if let Some(rest) = cur.strip_prefix("mov ") {
            if let Some((a, b)) = rest.split_once(", ") {
                if i + 1 < lines.len() && lines[i + 1].trim() == format!("mov {}, {}", b, a) {
                    out.push(lines[i].to_string());
                    i += 2;
                    continue;
                }
            }
        }

        // Pattern 7: redundant `b Lxxx` directly before `Lxxx:`
        if let Some(target) = cur.strip_prefix("b ") {
            if i + 1 < lines.len() && lines[i + 1].trim() == format!("{}:", target) {
                i += 1;
                continue;
            }
        }

        out.push(lines[i].to_string());
        i += 1;
    }

    let mut joined = out.join("\n");
    joined.push('\n');
    joined
}

fn peephole_x86_64(asm: String) -> String {
    let lines: Vec<&str> = asm.lines().collect();
    let mut out: Vec<String> = Vec::with_capacity(lines.len());
    let mut i = 0;

    while i < lines.len() {
        let cur = lines[i].trim();

        // Pattern 1: 4-instruction 16-byte stack push/pop roundtrip
        if cur == "sub rsp, 16" && i + 3 < lines.len() {
            let l1 = lines[i + 1].trim();
            let l2 = lines[i + 2].trim();
            let l3 = lines[i + 3].trim();
            if l1 == "mov qword ptr [rsp], rax" && l3 == "add rsp, 16" {
                if let Some(reg) = l2
                    .strip_prefix("mov ")
                    .and_then(|s| s.strip_suffix(", qword ptr [rsp]"))
                {
                    if reg != "rax" {
                        out.push(format!("    mov {}, rax", reg));
                    }
                    i += 4;
                    continue;
                }
            }
            if l1 == "movsd qword ptr [rsp], xmm0" && l3 == "add rsp, 16" {
                if let Some(reg) = l2
                    .strip_prefix("movsd ")
                    .and_then(|s| s.strip_suffix(", qword ptr [rsp]"))
                {
                    if reg != "xmm0" {
                        out.push(format!("    movapd {}, xmm0", reg));
                    }
                    i += 4;
                    continue;
                }
            }
        }

        // Pattern 2: self-move `mov r, r` / `movapd x, x`, but not `mov eax, eax`,
        // which clears the upper half of rax
        if let Some(rest) = cur
            .strip_prefix("mov ")
            .or_else(|| cur.strip_prefix("movapd "))
        {
            if let Some((a, b)) = rest.split_once(", ") {
                if a == b && !a.starts_with('e') {
                    i += 1;
                    continue;
                }
            }
        }

        // Pattern 3: `mov R, rax` immediately followed by `mov rax, R`
        if let Some(rest) = cur.strip_prefix("mov ") {
            if let Some((a, b)) = rest.split_once(", ") {
                if i + 1 < lines.len() && lines[i + 1].trim() == format!("mov {}, {}", b, a) {
                    out.push(lines[i].to_string());
                    i += 2;
                    continue;
                }
            }
        }

        // Pattern 4: redundant `jmp .Lxxx` directly before `.Lxxx:`
        if let Some(target) = cur.strip_prefix("jmp ") {
            if i + 1 < lines.len() && lines[i + 1].trim() == format!("{}:", target) {
                i += 1;
                continue;
            }
        }

        out.push(lines[i].to_string());
        i += 1;
    }

    let mut joined = out.join("\n");
    joined.push('\n');
    joined
}
