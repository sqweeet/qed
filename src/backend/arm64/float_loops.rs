//! Bounded float reuse inside call-free loops. d0..d2 are expression scratch,
//! d3..d5 hold literals, d6..d7 hold products, and locals start at d8.
use std::collections::HashMap;

use crate::opt::regalloc::RegPlan;
use crate::sema::ir::{TExpr, TExprKind, TStmt};
use crate::syntax::ast::{BinOp, Type};

use super::Codegen;

type Reg = &'static str;

#[derive(Default)]
pub(super) struct LoopFloats {
    constants: Vec<(u64, Reg)>,
    // Identity is local to the borrowed IR tree, just like struct scratch slots.
    products: HashMap<usize, Product>,
}

#[derive(Clone, Copy)]
struct Product {
    dst: Reg,
    // Compute in the guard at the original evaluation point. A use in
    // the body reads the register without repeating the multiplication.
    operands: Option<(Reg, Reg)>,
}

impl Codegen {
    pub(super) fn enter_float_loop(&mut self, stmt: &TStmt) {
        let mut plan = LoopFloats::default();
        let mut literals = Vec::new();
        plan.scan(stmt, &self.cur_plan, 0, &mut literals);
        literals.sort_by_key(|&(_, weight)| std::cmp::Reverse(weight));
        for ((bits, _), reg) in literals.into_iter().zip(["d3", "d4", "d5"]) {
            self.emit_load_flt_imm(reg, f64::from_bits(bits));
            plan.constants.push((bits, reg));
        }
        self.loop_floats = Some(plan);
    }

    pub(super) fn loop_literal(&self, value: f64) -> Option<Reg> {
        self.loop_floats
            .as_ref()?
            .constants
            .iter()
            .find(|(bits, _)| *bits == value.to_bits())
            .map(|&(_, reg)| reg)
    }

    pub(super) fn has_loop_product(&self, expr: &TExpr) -> bool {
        self.loop_floats.as_ref().is_some_and(|plan| {
            plan.products.contains_key(&(expr as *const TExpr as usize))
        })
    }

    pub(super) fn cached_loop_product(&self, expr: &TExpr) -> Option<Reg> {
        let plan = self.loop_floats.as_ref()?;
        let product = plan.products.get(&(expr as *const TExpr as usize))?;
        product.operands.is_none().then_some(product.dst)
    }

    pub(super) fn emit_loop_product(&mut self, expr: &TExpr) -> Option<Reg> {
        let plan = self.loop_floats.as_ref()?;
        let product = *plan.products.get(&(expr as *const TExpr as usize))?;
        if let Some((a, b)) = product.operands {
            self.ins(&format!("fmul {}, {}, {}", product.dst, a, b));
        }
        Some(product.dst)
    }
}

impl LoopFloats {
    fn scan(&mut self, stmt: &TStmt, regs: &RegPlan, depth: u32, literals: &mut Vec<(u64, u64)>) {
        let body = match stmt {
            TStmt::While { cond, body, .. } => {
                self.plan_products(cond, body, regs);
                collect_literals(cond, depth + 1, literals);
                body
            }
            TStmt::For { cond, body, .. } => {
                if let Some(cond) = cond {
                    collect_literals(cond, depth + 1, literals);
                }
                body
            }
            TStmt::StoreLocal { value, .. } => {
                collect_literals(value, depth, literals);
                return;
            }
            _ => return,
        };
        for stmt in body {
            self.scan(stmt, regs, depth + 1, literals);
        }
    }

    fn plan_products(&mut self, cond: &TExpr, body: &[TStmt], regs: &RegPlan) {
        let mut guards = Vec::new();
        visit_products(cond, &mut |expr, a, b| guards.push((expr, a, b)));
        let mut free = ["d6", "d7"].into_iter();
        // Only the straight-line prefix is dominated by the guard without
        // additional joins. Kill each product as soon as either input changes.
        for stmt in body {
            if guards.is_empty() {
                break;
            }
            let TStmt::StoreLocal { slot, value, .. } = stmt else {
                break;
            };
            visit_products(value, &mut |expr, a, b| {
                let Some(&(guard, _, _)) = guards.iter().find(|&&(_, x, y)| (a, b) == (x, y))
                else {
                    return;
                };
                let (Some(left), Some(right)) = (regs.reg_of(a), regs.reg_of(b)) else {
                    return;
                };
                let dst = if let Some(product) = self.products.get(&guard) {
                    product.dst
                } else {
                    let Some(dst) = free.next() else { return };
                    self.products.insert(guard, Product {
                        dst,
                        operands: Some((left, right)),
                    });
                    dst
                };
                self.products.insert(expr, Product { dst, operands: None });
            });
            guards.retain(|&(_, a, b)| a != *slot && b != *slot);
        }
    }
}

// Both sides of AND are evaluated on every successful iteration. In
// particular, never assume the same for OR, negation, or conditional calls.
fn visit_products(expr: &TExpr, visit: &mut impl FnMut(usize, usize, usize)) {
    let TExprKind::Binary { op, lhs, rhs, .. } = &expr.kind else { return };
    if *op != BinOp::And && lhs.ty != Type::Float {
        return;
    }
    if *op == BinOp::Mul {
        if let (TExprKind::LoadLocal(a), TExprKind::LoadLocal(b)) = (&lhs.kind, &rhs.kind) {
            visit(expr as *const TExpr as usize, *a, *b);
            return;
        }
    }
    visit_products(lhs, visit);
    visit_products(rhs, visit);
}

fn collect_literals(expr: &TExpr, depth: u32, literals: &mut Vec<(u64, u64)>) {
    let TExprKind::Binary { lhs, rhs, .. } = &expr.kind else { return };
    for operand in [lhs, rhs] {
        if let TExprKind::FloatLit(value) = operand.kind {
            let bits = value.to_bits();
            let weight = 10u64.pow(depth.min(6));
            if let Some((_, count)) = literals.iter_mut().find(|(b, _)| *b == bits) {
                *count = count.saturating_add(weight);
            } else if literals.len() < 32 {
                literals.push((bits, weight));
            }
        } else {
            collect_literals(operand, depth, literals);
        }
    }
}
