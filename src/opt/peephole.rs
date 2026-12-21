use crate::backend::Target;

/// Lightweight target-aware peephole pass on generated assembly:
/// eliminates redundant stack push/pop roundtrips and no-op moves.
pub fn peephole_asm(asm: String, target: Target) -> String {
    match target {
        Target::Arm64Macos => peephole_arm64(asm),
        Target::X86_64Linux => peephole_x86_64(asm),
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

        // Pattern 3: `stur x0, [x29, #OFF]` immediately followed by `ldur x0, [x29, #OFF]`
        if let Some(rest) = cur.strip_prefix("stur x0, ") {
            if i + 1 < lines.len() && lines[i + 1].trim() == format!("ldur x0, {}", rest) {
                out.push(lines[i].to_string());
                i += 2;
                continue;
            }
        }

        // Pattern 4: redundant `b Lxxx` directly before `Lxxx:`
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

        // Pattern 1: 4-instruction 16-byte stack push/pop roundtrip:
        //   sub rsp, 16
        //   mov qword ptr [rsp], rax
        //   mov REG, qword ptr [rsp]
        //   add rsp, 16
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

        // Pattern 2: redundant `jmp .Lxxx` directly before `.Lxxx:`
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
