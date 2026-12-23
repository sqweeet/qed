//! Local value numbering and scheduling for straight-line float assignments.
//! Only register inputs and arithmetic enter a block. Memory, calls, control
//! flow and checks end it. Operand order and individual f64 roundings stay intact.

use crate::sema::ir::{TExpr, TExprKind, TStmt};
use crate::syntax::ast::{BinOp, Type};

use super::Codegen;

type Reg = &'static str;
type Id = usize;

#[derive(Clone, Copy, PartialEq)]
enum Value {
    Input(Reg),
    Arithmetic(&'static str, Id, Id),
}

#[derive(Default)]
struct Block {
    values: Vec<Value>,
    // The final binding of each slot, in assignment order. A later copy
    // can become the preferred destination of the original operation.
    bindings: Vec<(usize, Id)>,
}

impl Block {
    fn intern(&mut self, value: Value) -> Id {
        if let Some(id) = self.values.iter().position(|&old| old == value) {
            return id;
        }
        self.values.push(value);
        self.values.len() - 1
    }

    fn expression(&mut self, cg: &Codegen, expr: &TExpr, depth: usize) -> Option<Id> {
        if depth > 16 || self.values.len() >= 32 || expr.ty != Type::Float {
            return None;
        }
        if let Some(reg) = cg.cached_loop_product(expr) {
            return Some(self.intern(Value::Input(reg)));
        }
        let value = match &expr.kind {
            TExprKind::LoadLocal(slot) => {
                if let Some(&(_, id)) = self.bindings.iter().find(|(s, _)| s == slot) {
                    return Some(id);
                }
                Value::Input(cg.cur_plan.reg_of(*slot)?)
            }
            TExprKind::FloatLit(f) => Value::Input(cg.loop_literal(*f)?),
            TExprKind::Binary { op, lhs, rhs, check_div_zero: false } => {
                let op = match op {
                    BinOp::Add => "fadd",
                    BinOp::Sub => "fsub",
                    BinOp::Mul => "fmul",
                    BinOp::Div => "fdiv",
                    _ => return None,
                };
                let a = self.expression(cg, lhs, depth + 1)?;
                let b = self.expression(cg, rhs, depth + 1)?;
                Value::Arithmetic(op, a, b)
            }
            _ => return None,
        };
        Some(self.intern(value))
    }

    fn collect(&mut self, cg: &Codegen, stmts: &[TStmt]) -> usize {
        let mut taken = 0;
        for stmt in stmts.iter().take(12) {
            let TStmt::StoreLocal { slot, value, .. } = stmt else { break };
            if value.ty != Type::Float || cg.cur_plan.reg_of(*slot).is_none() {
                break;
            }
            let before = self.values.len();
            let Some(id) = self.expression(cg, value, 0) else {
                self.values.truncate(before);
                break;
            };
            if let TExprKind::LoadLocal(src) = value.kind {
                // Only discard an already defined temporary whose sole use
                // in the entire function is this copy.
                if cg.float_reads.get(&src) == Some(&1) {
                    self.bindings.retain(|&(s, _)| s != src);
                }
            }
            self.bindings.retain(|&(s, _)| s != *slot);
            self.bindings.push((*slot, id));
            taken += 1;
        }
        taken
    }

    fn schedule(&self, cg: &Codegen) -> Option<Vec<String>> {
        let n = self.values.len();
        let mut locations = vec![None; n];
        let mut preferred = vec![None; n];
        let mut uses = vec![0_usize; n];
        let mut pending = 0;
        for (id, &value) in self.values.iter().enumerate() {
            match value {
                Value::Input(reg) => locations[id] = Some(reg),
                Value::Arithmetic(_, a, b) => {
                    uses[a] += 1;
                    uses[b] += 1;
                    pending += 1;
                }
            }
        }
        for &(slot, id) in &self.bindings {
            // Leave parallel copies of original inputs (e.g. swaps) to
            // the regular emitter, which preserves assignment order.
            if matches!(self.values[id], Value::Input(_)) {
                return None;
            }
            preferred[id] = Some(cg.cur_plan.reg_of(slot)?);
            uses[id] += 1;
        }

        let mut code = Vec::new();
        while pending > 0 {
            let mut progress = false;
            for (id, &value) in self.values.iter().enumerate() {
                let Value::Arithmetic(op, a, b) = value else { continue };
                if locations[id].is_some() {
                    continue;
                }
                let (Some(left), Some(right)) = (locations[a], locations[b]) else { continue };
                // A destination is free when every use of its current value
                // has already executed or is an input of this instruction.
                let free = |reg: Reg| {
                    locations.iter().enumerate().all(|(old, &loc)| {
                        loc != Some(reg)
                            || uses[old] <= usize::from(a == old) + usize::from(b == old)
                    })
                };
                let dst = match preferred[id] {
                    Some(reg) if free(reg) => reg,
                    Some(_) => continue,
                    None => {
                        let Some(reg) = ["d0", "d1", "d2"].into_iter().find(|&r| free(r))
                        else { continue };
                        reg
                    }
                };
                code.push(format!("{} {}, {}, {}", op, dst, left, right));
                locations[id] = Some(dst);
                uses[a] -= 1;
                uses[b] -= 1;
                pending -= 1;
                progress = true;
                break;
            }
            // Anti-dependency cycle or too many live temporaries. Nothing
            // has been emitted yet, so the original block is still usable.
            if !progress {
                return None;
            }
        }
        for &(slot, id) in &self.bindings {
            let dst = cg.cur_plan.reg_of(slot)?;
            let src = locations[id]?;
            if src != dst {
                code.push(format!("fmov {}, {}", dst, src));
            }
        }
        Some(code)
    }
}

impl Codegen {
    pub(super) fn emit_stmts(&mut self, mut stmts: &[TStmt], slot_types: &[Type]) {
        while let Some((first, rest)) = stmts.split_first() {
            if self.opt_enabled && matches!(first, TStmt::StoreLocal { value, .. } if value.ty == Type::Float) {
                let mut block = Block::default();
                let taken = block.collect(self, stmts);
                if taken > 0 {
                    if let Some(code) = block.schedule(self) {
                        for ins in code {
                            self.ins(&ins);
                        }
                        stmts = &stmts[taken..];
                        continue;
                    }
                }
            }
            self.emit_stmt(first, slot_types);
            stmts = rest;
        }
    }
}
