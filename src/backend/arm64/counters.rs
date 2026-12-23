//! If-conversion for short, side-effect-free counter updates in loops.
//! A condition partitions one scalar by equality to at most seven literals.
//! Bit 7 covers every other value. The high byte repeats those cases for
//! an initially true flag, the low byte for an initially false flag.

use crate::opt::regalloc::RegPlan;
use crate::sema::ir::{TExpr, TExprKind, TStmt};
use crate::syntax::ast::{BinOp, Type, UnaryOp};

use super::Codegen;

type Reg = &'static str;
const INITIAL_FLAG: u16 = 0xff00;

#[derive(Copy, Clone, PartialEq, Eq)]
pub(super) enum CounterKey {
    Local(Reg),
    Indexed,
}

pub(super) struct CounterPlan {
    pub(super) key: CounterKey,
    pub(super) literals: Vec<i64>,
    pub(super) adds: Vec<(Reg, u8, Option<(Reg, bool)>)>,
    pub(super) flag_out: Option<(Reg, u8)>,
}

struct Updates {
    key: Option<CounterKey>,
    literals: Vec<i64>,
    flag: Option<Reg>,
    flag_value: u16,
    increments: Vec<(Reg, u16)>,
    budget: usize,
}

fn bind<T: Copy + Eq>(slot: &mut Option<T>, reg: T) -> Option<()> {
    (*slot.get_or_insert(reg) == reg).then_some(())
}

impl Updates {
    fn new() -> Self {
        Self {
            key: None,
            literals: Vec::new(),
            flag: None,
            flag_value: INITIAL_FLAG,
            increments: Vec::new(),
            budget: 24,
        }
    }

    fn predicate(&mut self, expr: &TExpr, regs: &RegPlan) -> Option<u16> {
        self.budget = self.budget.checked_sub(1)?;
        match &expr.kind {
            TExprKind::LoadLocal(s) if expr.ty == Type::Bool => {
                bind(&mut self.flag, regs.reg_of(*s)?)?;
                Some(self.flag_value)
            }
            TExprKind::Unary { op: UnaryOp::Not, expr } => Some(!self.predicate(expr, regs)?),
            TExprKind::Binary { op, lhs, rhs, .. } => match op {
                BinOp::And => Some(self.predicate(lhs, regs)? & self.predicate(rhs, regs)?),
                BinOp::Or => Some(self.predicate(lhs, regs)? | self.predicate(rhs, regs)?),
                BinOp::Eq | BinOp::Neq if matches!(lhs.ty, Type::U8 | Type::Int | Type::Enum(..)) => {
                    let TExprKind::LoadLocal(s) = lhs.kind else { return None };
                    let TExprKind::IntLit(n @ 0..=4095) = rhs.kind else { return None };
                    bind(&mut self.key, CounterKey::Local(regs.reg_of(s)?))?;
                    let index = self.literals.iter().position(|&k| k == n).unwrap_or_else(|| {
                        self.literals.push(n);
                        self.literals.len() - 1
                    });
                    if index >= 7 {
                        return None;
                    }
                    let eq = 0x0101 << index;
                    Some(if *op == BinOp::Eq { eq } else { !eq })
                }
                _ => None,
            },
            _ => None,
        }
    }

    fn collect(&mut self, stmt: &TStmt, active: u16, regs: &RegPlan) -> Option<()> {
        self.budget = self.budget.checked_sub(1)?;
        match stmt {
            TStmt::If { cond, then_body, else_body, .. } => {
                let mask = self.predicate(cond, regs)?;
                for child in then_body {
                    self.collect(child, active & mask, regs)?;
                }
                for child in else_body.iter().flatten() {
                    self.collect(child, active & !mask, regs)?;
                }
            }
            TStmt::StoreLocal { slot, value, .. } => {
                let dst = regs.reg_of(*slot)?;
                match &value.kind {
                    TExprKind::BoolLit(b) => {
                        bind(&mut self.flag, dst)?;
                        if *b {
                            self.flag_value |= active;
                        } else {
                            self.flag_value &= !active;
                        }
                    }
                    TExprKind::Binary { op: BinOp::Add, lhs, rhs, .. }
                        if value.ty == Type::Int
                            && matches!(lhs.kind, TExprKind::LoadLocal(s) if s == *slot)
                            && matches!(rhs.kind, TExprKind::IntLit(1)) =>
                    {
                        if let Some((_, old)) = self.increments.iter_mut().find(|(r, _)| *r == dst) {
                            // An increment mask represents at most one add per path.
                            if *old & active != 0 {
                                return None;
                            }
                            *old |= active;
                        } else {
                            self.increments.push((dst, active));
                        }
                    }
                    _ => return None,
                }
            }
            _ => return None,
        }
        Some(())
    }
}

impl CounterPlan {
    pub(super) fn analyze(stmt: &TStmt, regs: &RegPlan) -> Option<Self> {
        let mut plan = Updates::new();
        plan.collect(stmt, u16::MAX, regs)?;
        Self::validate(plan)
    }

    // A direct indexed comparison has no local holding the loaded byte.
    // Only its initial comparison may read memory. The rest must be pure.
    pub(super) fn direct(stmt: &TStmt, regs: &RegPlan) -> Option<Self> {
        let TStmt::If { cond, then_body, else_body, .. } = stmt else { return None };
        let TExprKind::Binary { op, rhs, .. } = &cond.kind else { return None };
        let TExprKind::IntLit(n @ 0..=255) = rhs.kind else { return None };
        let mask = match op {
            BinOp::Eq => 0x0101,
            BinOp::Neq => !0x0101,
            _ => return None,
        };
        let mut plan = Updates::new();
        plan.key = Some(CounterKey::Indexed);
        plan.literals.push(n);
        for child in then_body {
            plan.collect(child, mask, regs)?;
        }
        for child in else_body.iter().flatten() {
            plan.collect(child, !mask, regs)?;
        }
        Self::validate(plan)
    }

    fn validate(plan: Updates) -> Option<Self> {
        let key = plan.key?;
        if plan.increments.is_empty() || plan.increments.len() > 3 {
            return None;
        }

        // Validate the whole transformation before emitting any instructions.
        // A changed flag must be a function of the input key alone.
        let flag_out = if plan.flag_value != INITIAL_FLAG {
            let [lo, hi] = plan.flag_value.to_le_bytes();
            if lo != hi {
                return None;
            }
            Some((plan.flag?, lo))
        } else {
            None
        };
        let mut adds = Vec::new();
        for &(reg, mask) in &plan.increments {
            let [lo, hi] = mask.to_le_bytes();
            if key == CounterKey::Local(reg) || (lo != hi && lo != 0 && hi != 0) {
                return None;
            }
            let guard = if lo == hi { None } else { Some((plan.flag?, hi != 0)) };
            adds.push((reg, lo | hi, guard));
        }

        Some(Self { key, literals: plan.literals, adds, flag_out })
    }
}

impl Codegen {
    pub(super) fn try_emit_counter_if(&mut self, stmt: &TStmt) -> Option<()> {
        let CounterPlan { key: CounterKey::Local(key), literals, adds, flag_out } =
            CounterPlan::analyze(stmt, &self.cur_plan)? else { return None };
        let mut saved = false;
        for (reg, mask, guard) in adds {
            if mask == 0 {
                continue;
            }
            let mut cc = self.emit_key_test(key, &literals, mask);
            if !saved && flag_out.is_some_and(|(_, out)| out == mask) {
                self.ins(&format!("cset x9, {}", cc));
                saved = true;
            }
            if let Some((flag, positive)) = guard {
                // On a failed key test, set Z so the increment is skipped.
                let nzcv = if positive { 4 } else { 0 };
                self.ins(&format!("ccmp {}, #0, #{}, {}", flag, nzcv, cc));
                cc = if positive { "ne" } else { "eq" };
            }
            self.ins(&format!("cinc {0}, {0}, {1}", reg, cc));
        }
        if let Some((flag, mask)) = flag_out {
            if saved {
                self.ins(&format!("mov {}, x9", flag));
            } else {
                let cc = self.emit_key_test(key, &literals, mask);
                self.ins(&format!("cset {}, {}", flag, cc));
            }
        }
        Some(())
    }

    fn emit_key_test(&mut self, key: Reg, literals: &[i64], mask: u8) -> &'static str {
        let inverted = mask & 0x80 != 0;
        let values = if inverted { !mask } else { mask };
        let mut tests: Vec<_> = literals.iter().enumerate()
            .filter(|(i, _)| values & (1 << i) != 0)
            .map(|(_, n)| *n)
            .collect();
        // CMP can use a 12-bit immediate. CCMP is limited to five bits.
        tests.sort_unstable_by(|a, b| b.cmp(a));
        if let Some((first, rest)) = tests.split_first() {
            self.ins(&format!("cmp {}, #{}", key, first));
            for &n in rest {
                if n < 32 {
                    self.ins(&format!("ccmp {}, #{}, #4, ne", key, n));
                } else {
                    self.emit_load_imm("x10", n);
                    self.ins(&format!("ccmp {}, x10, #4, ne", key));
                }
            }
        } else {
            self.ins("cmp xzr, xzr");
            return if inverted { "eq" } else { "ne" };
        }
        if inverted { "ne" } else { "eq" }
    }
}
