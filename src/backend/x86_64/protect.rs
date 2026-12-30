use crate::sema::ir::{ConstEncoding, FlattenedBlock, OpaquePredKind, StateTransition};
use crate::syntax::ast::Type;

use super::Codegen;

impl Codegen {
    /// Emits lazy in-place decryption for a rolling-XOR encrypted string literal into `rax`.
    ///
    /// The flag is 0 for encrypted, 1 while one thread decrypts and 2 when the
    /// text can be read. Other threads wait for the 2.
    pub(super) fn emit_encrypted_str(&mut self, bytes: &[u8], key: u8, step: u8) {
        let id = self.encrypted_strings.len();
        self.encrypted_strings.push(bytes.to_vec());

        let decode_lbl = self.next_label("estr_decode");
        let loop_lbl = self.next_label("estr_loop");
        let wait_lbl = self.next_label("estr_wait");
        let ready_lbl = self.next_label("estr_ready");
        let done_lbl = self.next_label("estr_done");
        let flag = format!("byte ptr [rip + .Lqed_estr_flg_{id}]");

        self.ins(&format!("cmp {flag}, 2"));
        self.ins(&format!("je {done_lbl}"));
        self.ins("xor eax, eax");
        self.ins("mov ecx, 1");
        self.ins(&format!("lock cmpxchg {flag}, cl"));
        self.ins(&format!("je {decode_lbl}"));
        self.line(&format!("{wait_lbl}:"));
        self.ins("pause");
        self.ins(&format!("cmp {flag}, 2"));
        self.ins(&format!("jne {wait_lbl}"));
        self.ins(&format!("jmp {done_lbl}"));
        self.line(&format!("{decode_lbl}:"));
        self.ins(&format!("lea rax, [rip + .Lqed_estr_buf_{id}]"));
        self.ins("xor rcx, rcx");
        self.emit_load_imm("r10", bytes.len() as i64);
        self.ins(&format!("mov r11d, {key}"));
        self.line(&format!("{loop_lbl}:"));
        self.ins("cmp rcx, r10");
        self.ins(&format!("jge {ready_lbl}"));
        self.ins("movzx edx, byte ptr [rax + rcx]");
        self.ins("xor edx, r11d");
        self.ins("mov byte ptr [rax + rcx], dl");
        self.ins(&format!("add r11d, {step}"));
        self.ins("inc rcx");
        self.ins(&format!("jmp {loop_lbl}"));
        self.line(&format!("{ready_lbl}:"));
        self.ins(&format!("mov {flag}, 2"));
        self.line(&format!("{done_lbl}:"));
        self.ins(&format!("lea rax, [rip + .Lqed_estr_buf_{id}]"));
    }

    /// Emits MBA / XOR constant decoding sequence into `rax`.
    pub(super) fn emit_encoded_int(&mut self, enc: ConstEncoding) {
        match enc {
            ConstEncoding::XorAdd { encoded, key, salt } => {
                self.emit_load_imm("rax", encoded);
                self.emit_load_imm("r10", salt);
                self.emit_load_imm("r11", key);
                self.ins("sub rax, r10");
                self.ins("xor rax, r11");
            }
            ConstEncoding::AddXor { encoded, key, salt } => {
                self.emit_load_imm("rax", encoded);
                self.emit_load_imm("r10", key);
                self.emit_load_imm("r11", salt);
                self.ins("xor rax, r10");
                self.ins("sub rax, r11");
            }
            ConstEncoding::TripleMba {
                encoded,
                k1,
                k2,
                k3,
            } => {
                self.emit_load_imm("rax", encoded);
                self.emit_load_imm("r10", k1);
                self.ins("xor rax, r10");
                self.emit_load_imm("r10", k2);
                self.ins("add rax, r10");
                self.emit_load_imm("r10", k3);
                self.ins("xor rax, r10");
            }
        }
    }

    /// Evaluates a mathematically proven always-true 64-bit predicate into `rax` (always 1).
    pub(super) fn emit_opaque_predicate(&mut self, kind: OpaquePredKind, witness_slot: usize) {
        self.emit_load_local_int(witness_slot, "r10");
        match kind {
            OpaquePredKind::ConsecutiveEven => {
                // ((x * (x + 1)) & 1) == 0
                self.ins("lea r11, [r10 + 1]");
                self.ins("imul r11, r10");
                self.ins("test r11, 1");
                self.ins("sete al");
                self.ins("movzx rax, al");
            }
            OpaquePredKind::SquareMod4 => {
                // ((x * x) & 2) == 0
                self.ins("mov r11, r10");
                self.ins("imul r11, r10");
                self.ins("test r11, 2");
                self.ins("sete al");
                self.ins("movzx rax, al");
            }
            OpaquePredKind::MbaAddIdentity(k) => {
                // ((x | k) + (x & k)) == (x + k)
                self.emit_load_imm("r11", k);
                self.ins("mov rcx, r10");
                self.ins("or rcx, r11");
                self.ins("mov rdx, r10");
                self.ins("and rdx, r11");
                self.ins("add rcx, rdx");
                self.ins("lea rdx, [r10 + r11]");
                self.ins("cmp rcx, rdx");
                self.ins("sete al");
                self.ins("movzx rax, al");
            }
        }
    }

    /// Emits Control Flow Flattening state machine dispatcher and shuffled blocks on x86_64.
    pub(super) fn emit_state_machine(
        &mut self,
        state_slot: usize,
        entry_id: i64,
        exit_id: i64,
        xor_key: i64,
        blocks: &[FlattenedBlock],
        slot_types: &[Type],
    ) {
        let dispatch_lbl = self.next_label("cff_dispatch");
        let done_lbl = self.next_label("cff_done");
        let blk_lbls: Vec<String> = blocks
            .iter()
            .map(|_| self.next_label("cff_blk"))
            .collect();

        self.emit_load_imm("rax", entry_id ^ xor_key);
        self.emit_store_local_int(state_slot, "rax");

        self.line(&format!("{}:", dispatch_lbl));
        self.emit_load_local_int(state_slot, "r10");
        self.emit_load_imm("r11", xor_key);
        self.ins("xor r10, r11");

        self.emit_load_imm("r11", exit_id);
        self.ins("cmp r10, r11");
        self.ins(&format!("je {}", done_lbl));

        for (blk, lbl) in blocks.iter().zip(blk_lbls.iter()) {
            self.emit_load_imm("r11", blk.state_id);
            self.ins("cmp r10, r11");
            self.ins(&format!("je {}", lbl));
        }
        self.ins(&format!("jmp {}", done_lbl));

        for (blk, lbl) in blocks.iter().zip(blk_lbls.iter()) {
            self.line(&format!("{}:", lbl));
            for stmt in &blk.stmts {
                self.emit_stmt(stmt, slot_types);
            }
            match &blk.transition {
                StateTransition::Exit => {
                    self.ins(&format!("jmp {}", done_lbl));
                }
                StateTransition::Goto { next, opaque_fake } => {
                    if let Some((pred, witness_slot, fake_id)) = opaque_fake {
                        self.emit_opaque_predicate(*pred, *witness_slot);
                        self.emit_load_imm("r10", *next ^ xor_key);
                        self.emit_load_imm("r11", *fake_id ^ xor_key);
                        self.ins("test rax, rax");
                        self.ins("cmovne rax, r10");
                        self.ins("cmove rax, r11");
                        self.emit_store_local_int(state_slot, "rax");
                    } else {
                        self.emit_load_imm("rax", *next ^ xor_key);
                        self.emit_store_local_int(state_slot, "rax");
                    }
                    self.ins(&format!("jmp {}", dispatch_lbl));
                }
                StateTransition::Branch {
                    cond,
                    then_id,
                    else_id,
                } => {
                    self.emit_expr(cond, slot_types);
                    self.emit_load_imm("r10", *then_id ^ xor_key);
                    self.emit_load_imm("r11", *else_id ^ xor_key);
                    self.ins("test rax, rax");
                    self.ins("cmovne rax, r10");
                    self.ins("cmove rax, r11");
                    self.emit_store_local_int(state_slot, "rax");
                    self.ins(&format!("jmp {}", dispatch_lbl));
                }
            }
        }

        self.line(&format!("{}:", done_lbl));
    }
}
