//! NEON byte classification. Each comparison produces 16 all-ones/zero
//! lanes. Use the same truth tables as the scalar counter emitter.
use crate::opt::regalloc::SlotLoc;
use crate::sema::ir::{TExprKind, TStmt};
use crate::syntax::ast::Type;

use super::counters::{CounterKey, CounterPlan};
use super::vector::VectorLoop;
use super::Codegen;

impl Codegen {
    pub(super) fn try_emit_byte_scan(
        &mut self,
        body: &[TStmt],
        range: &VectorLoop<'_>,
    ) -> bool {
        let (load, key, plan) = match body {
            [TStmt::StoreLocal { slot, value, .. }, branch @ TStmt::If { .. }] => {
                let Some(reg) = self.cur_plan.reg_of(*slot) else { return false };
                (value, CounterKey::Local(reg), CounterPlan::analyze(branch, &self.cur_plan))
            }
            [branch @ TStmt::If { cond, .. }] => {
                let TExprKind::Binary { lhs, .. } = &cond.kind else { return false };
                (lhs.as_ref(), CounterKey::Indexed, CounterPlan::direct(branch, &self.cur_plan))
            }
            _ => return false,
        };
        let Some(plan) = plan else { return false };
        if key != plan.key || plan.literals.iter().any(|&n| !(0..=255).contains(&n)) {
            return false;
        }

        // v0 = bytes, v1 = carry, v2 = current flags. Keep v3..v7 intact
        // for enclosing float loops and v8..v15 for the calling convention.
        // The upper bank can also contain leaf-function locals.
        let n = plan.literals.len();
        let constants = 30 - 2 * n;
        let comparisons = constants + n;
        if self.cur_plan.locations.iter().any(|loc| match loc {
            SlotLoc::Reg(r) => r.strip_prefix('d').and_then(|s| s.parse::<usize>().ok())
                .is_some_and(|d| d >= constants),
            _ => false,
        }) {
            return false;
        }

        if !self.begin_vector(range, load, Type::U8, 16) {
            return false;
        }
        let vector = self.next_label("neon_scan");
        for (j, literal) in plan.literals.iter().enumerate() {
            self.ins(&format!("movi v{}.16b, #{}", constants + j, literal));
        }
        let guarded = plan.adds.iter().find_map(|&(_, _, guard)| guard);
        if let Some((flag, _)) = guarded {
            self.ins(&format!("cmp {}, #0", flag));
            self.ins("csetm x9, ne");
            self.ins("dup v1.16b, w9");
        }

        self.line(&format!("{}:", vector));
        self.ins("ldr q0, [x17], #16");
        for j in 0..n {
            self.ins(&format!("cmeq v{}.16b, v0.16b, v{}.16b", comparisons + j, constants + j));
        }
        if let Some((_, mask)) = plan.flag_out {
            self.emit_lane_mask(2, mask, comparisons, n);
            if guarded.is_some() {
                // The incoming flag of lane zero comes from the preceding
                // block (or the original scalar flag on the first block).
                self.ins("ext v31.16b, v1.16b, v2.16b, #15");
                self.ins("mov v1.16b, v2.16b");
            }
        }
        for &(dst, mask, guard) in &plan.adds {
            if mask == 0 {
                continue;
            }
            let source = if plan.flag_out.is_some_and(|(_, flag)| flag == mask) {
                2
            } else if mask.is_power_of_two() && mask < 0x80 {
                comparisons + mask.trailing_zeros() as usize
            } else {
                self.emit_lane_mask(30, mask, comparisons, n);
                30
            };
            let selected = if let Some((_, positive)) = guard {
                let incoming = if plan.flag_out.is_some() { 31 } else { 1 };
                let op = if positive { "and" } else { "bic" };
                self.ins(&format!("{} v30.16b, v{}.16b, v{}.16b", op, source, incoming));
                30
            } else {
                source
            };
            // Sum is in [-16,0]. Sign extend before subtracting from the
            // wrapping i64 counter, so even very long inputs cannot lose hits.
            self.ins(&format!("addv b30, v{}.16b", selected));
            self.ins("smov x9, v30.b[0]");
            self.ins(&format!("sub {0}, {0}, x9", dst));
        }
        self.ins("subs x16, x16, #1");
        self.ins(&format!("b.ne {}", vector));

        // These locals can be observed after the loop even with no tail.
        if let CounterKey::Local(key) = key {
            self.ins("umov w9, v0.b[15]");
            self.ins(&format!("mov {}, x9", key));
        }
        if let Some((flag, _)) = plan.flag_out {
            self.ins("umov w9, v2.b[15]");
            self.ins(&format!("and {}, x9, #1", flag));
        }
        true
    }

    fn emit_lane_mask(&mut self, dst: usize, mask: u8, first: usize, n: usize) {
        let invert = mask & 0x80 != 0;
        let bits = if invert { !mask } else { mask };
        let mut lanes = (0..n).filter(|i| bits & (1 << i) != 0).map(|i| first + i);
        let Some(mut src) = lanes.next() else {
            self.ins(&format!("movi v{}.16b, #{}", dst, if invert { 255 } else { 0 }));
            return;
        };
        for other in lanes {
            self.ins(&format!("orr v{}.16b, v{}.16b, v{}.16b", dst, src, other));
            src = dst;
        }
        if invert {
            self.ins(&format!("mvn v{}.16b, v{}.16b", dst, src));
        } else if src != dst {
            self.ins(&format!("mov v{}.16b, v{}.16b", dst, src));
        }
    }
}
