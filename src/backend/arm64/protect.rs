use crate::sema::ir::{ConstEncoding, FlattenedBlock, OpaquePredKind, StateTransition};
use crate::syntax::ast::Type;

use super::Codegen;

impl Codegen {
    /// Emits lazy in-place decryption for a rolling-XOR encrypted string literal,
    /// returning the decrypted C-string pointer in `x0`.
    ///
    /// The flag is 0 for encrypted, 1 while one thread decrypts and 2 when the
    /// text can be read. Other threads wait for the 2.
    pub(super) fn emit_encrypted_str(&mut self, bytes: &[u8], key: u8, step: u8) {
        let id = self.encrypted_strings.len();
        self.encrypted_strings.push(bytes.to_vec());

        let claim_lbl = self.next_label("estr_claim");
        let loop_lbl = self.next_label("estr_loop");
        let wait_lbl = self.next_label("estr_wait");
        let ready_lbl = self.next_label("estr_ready");
        let done_lbl = self.next_label("estr_done");

        self.ins(&format!("adrp x0, Lqed_estr_buf_{id}@PAGE"));
        self.ins(&format!("add x0, x0, Lqed_estr_buf_{id}@PAGEOFF"));
        self.ins(&format!("adrp x9, Lqed_estr_flg_{id}@PAGE"));
        self.ins(&format!("add x9, x9, Lqed_estr_flg_{id}@PAGEOFF"));
        self.line(&format!("{wait_lbl}:"));
        self.ins("ldarb w10, [x9]");
        self.ins("cmp w10, #2");
        self.ins(&format!("b.eq {done_lbl}"));
        self.ins(&format!("cbz w10, {claim_lbl}"));
        self.ins("yield");
        self.ins(&format!("b {wait_lbl}"));
        self.line(&format!("{claim_lbl}:"));
        self.ins("ldaxrb w10, [x9]");
        self.ins(&format!("cbnz w10, {wait_lbl}"));
        self.ins("mov w10, #1");
        self.ins("stxrb w11, w10, [x9]");
        self.ins(&format!("cbnz w11, {claim_lbl}"));
        self.ins("movz x10, #0");
        self.emit_load_imm("x11", bytes.len() as i64);
        self.ins(&format!("movz w12, #{key}"));
        self.line(&format!("{loop_lbl}:"));
        self.ins("cmp x10, x11");
        self.ins(&format!("b.ge {ready_lbl}"));
        self.ins("ldrb w13, [x0, x10]");
        self.ins("eor w13, w13, w12");
        self.ins("strb w13, [x0, x10]");
        self.ins(&format!("add w12, w12, #{step}"));
        self.ins("add x10, x10, #1");
        self.ins(&format!("b {loop_lbl}"));
        self.line(&format!("{ready_lbl}:"));
        self.ins("mov w10, #2");
        self.ins("stlrb w10, [x9]");
        self.line(&format!("{done_lbl}:"));
    }

    /// Emits MBA / XOR constant decoding sequence, placing decoded i64 in `x0`.
    pub(super) fn emit_encoded_int(&mut self, enc: ConstEncoding) {
        match enc {
            ConstEncoding::XorAdd { encoded, key, salt } => {
                self.emit_load_imm("x10", encoded);
                self.emit_load_imm("x11", salt);
                self.emit_load_imm("x12", key);
                self.ins("sub x0, x10, x11");
                self.ins("eor x0, x0, x12");
            }
            ConstEncoding::AddXor { encoded, key, salt } => {
                self.emit_load_imm("x10", encoded);
                self.emit_load_imm("x11", key);
                self.emit_load_imm("x12", salt);
                self.ins("eor x0, x10, x11");
                self.ins("sub x0, x0, x12");
            }
            ConstEncoding::TripleMba {
                encoded,
                k1,
                k2,
                k3,
            } => {
                self.emit_load_imm("x10", encoded);
                self.emit_load_imm("x11", k1);
                self.ins("eor x10, x10, x11");
                self.emit_load_imm("x11", k2);
                self.ins("add x10, x10, x11");
                self.emit_load_imm("x11", k3);
                self.ins("eor x0, x10, x11");
            }
        }
    }

    /// Evaluates a mathematically proven always-true 64-bit predicate over `witness_slot`,
    /// leaving `1` in `x0`.
    pub(super) fn emit_opaque_predicate(&mut self, kind: OpaquePredKind, witness_slot: usize) {
        self.emit_load_local(witness_slot, "x10");
        match kind {
            OpaquePredKind::ConsecutiveEven => {
                // ((x * (x + 1)) & 1) == 0
                self.ins("add x11, x10, #1");
                self.ins("mul x11, x10, x11");
                self.ins("tst x11, #1");
                self.ins("cset x0, eq");
            }
            OpaquePredKind::SquareMod4 => {
                // ((x * x) & 2) == 0
                self.ins("mul x11, x10, x10");
                self.ins("tst x11, #2");
                self.ins("cset x0, eq");
            }
            OpaquePredKind::MbaAddIdentity(k) => {
                // ((x | k) + (x & k)) == (x + k)
                self.emit_load_imm("x11", k);
                self.ins("orr x12, x10, x11");
                self.ins("and x13, x10, x11");
                self.ins("add x12, x12, x13");
                self.ins("add x13, x10, x11");
                self.ins("cmp x12, x13");
                self.ins("cset x0, eq");
            }
        }
    }

    /// `b.eq` reaches 1 MB, and a function with a large literal is longer.
    fn far_if_equal(&mut self, target: &str) {
        let next = self.next_label("cff_next");
        self.ins(&format!("b.ne {next}"));
        self.ins(&format!("b {target}"));
        self.line(&format!("{next}:"));
    }

    /// Emits a Control Flow Flattening state machine dispatcher and its shuffled blocks.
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

        // Store initial XOR-encoded entry state
        self.emit_load_imm("x0", entry_id ^ xor_key);
        self.emit_store_local(state_slot, "x0");

        // Central dispatcher loop
        self.line(&format!("{}:", dispatch_lbl));
        self.emit_load_local(state_slot, "x10");
        self.emit_load_imm("x11", xor_key);
        self.ins("eor x10, x10, x11");

        self.emit_load_imm("x11", exit_id);
        self.ins("cmp x10, x11");
        self.far_if_equal(&done_lbl);

        for (blk, lbl) in blocks.iter().zip(blk_lbls.iter()) {
            self.emit_load_imm("x11", blk.state_id);
            self.ins("cmp x10, x11");
            self.far_if_equal(lbl);
        }
        self.ins(&format!("b {}", done_lbl));

        // Shuffled basic blocks (real + decoys)
        for (blk, lbl) in blocks.iter().zip(blk_lbls.iter()) {
            self.line(&format!("{}:", lbl));
            for stmt in &blk.stmts {
                self.emit_stmt(stmt, slot_types);
            }
            match &blk.transition {
                StateTransition::Exit => {
                    self.ins(&format!("b {}", done_lbl));
                }
                StateTransition::Goto { next, opaque_fake } => {
                    if let Some((pred, witness_slot, fake_id)) = opaque_fake {
                        self.emit_opaque_predicate(*pred, *witness_slot);
                        self.emit_load_imm("x11", *next ^ xor_key);
                        self.emit_load_imm("x12", *fake_id ^ xor_key);
                        self.ins("cmp x0, #0");
                        self.ins("csel x0, x11, x12, ne");
                        self.emit_store_local(state_slot, "x0");
                    } else {
                        self.emit_load_imm("x0", *next ^ xor_key);
                        self.emit_store_local(state_slot, "x0");
                    }
                    self.ins(&format!("b {}", dispatch_lbl));
                }
                StateTransition::Branch {
                    cond,
                    then_id,
                    else_id,
                } => {
                    self.emit_expr(cond, slot_types);
                    self.emit_load_imm("x11", *then_id ^ xor_key);
                    self.emit_load_imm("x12", *else_id ^ xor_key);
                    self.ins("cmp x0, #0");
                    self.ins("csel x0, x11, x12, ne");
                    self.emit_store_local(state_slot, "x0");
                    self.ins(&format!("b {}", dispatch_lbl));
                }
            }
        }

        self.line(&format!("{}:", done_lbl));
    }
}
