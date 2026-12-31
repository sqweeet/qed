//! Goes through a function in the order in which it runs.

use std::collections::HashSet;

use crate::sema::ir::{TExpr, TExprKind, TFunction, TStmt};
use crate::syntax::ast::{BinOp, Type};

use super::super::state::Path;
use super::super::types::Types;
use super::super::walk::{each_expr, each_expr_in, each_stmt_in, operands_mut, substitute};
use super::super::writes::{place, Writes};
use super::facts::{meet, Facts, Names, New, Value, Var, ANY};
use super::Failed;

pub(super) struct Pass<'a> {
    func: &'a TFunction,
    pub(super) types: &'a Types<'a>,
    writes: &'a Writes,
    pub(super) failed: &'a mut Failed,
    pub(super) facts: Facts,
}

pub(super) fn check(func: &TFunction, (types, writes): (&Types, &Writes), failed: &mut Failed) {
    let facts = Facts { vars: vec![Var::default(); func.slot_types.len()], live: true, late: Vec::new() };
    let mut pass = Pass { func, types, writes, failed, facts };
    for (index, (_, slot, ty)) in func.params.iter().enumerate() {
        let arg = (func.key.clone(), index);
        let is_new = func.param_owned.get(index) == Some(&true) && pass.holds_nodes(ty) && !pass.failed.given.contains(&arg);
        if is_new {
            let aims = if pass.failed.aimed.contains(&arg) { vec![(ANY, Names::new())] } else { Vec::new() };
            pass.facts.vars[*slot].new = Some(New { aims, ..New::default() });
        }
    }
    pass.block(&func.body);
    pass.facts.too_late(None);
    for (slot, offset) in std::mem::take(&mut pass.facts.late) {
        pass.fail_field(&func.slot_types[slot], offset);
    }
}

impl Pass<'_> {
    fn block(&mut self, stmts: &[TStmt]) {
        stmts.iter().for_each(|stmt| self.stmt(stmt));
    }

    fn stmt(&mut self, stmt: &TStmt) {
        match stmt {
            TStmt::StoreLocal { slot, value, .. } => {
                let is_move = matches!(value.kind, TExprKind::Move { .. });
                let mut value = self.eval(value);
                value.var.forget(&|(root, _)| root == slot);
                self.facts.forget_slot(*slot);
                if let Some(old) = value.slot.filter(|old| old != slot) {
                    value.var.same.insert((old, Vec::new()));
                    match is_move {
                        true => self.facts.vars[old].new = None,
                        false => {
                            self.facts.end(old);
                            value.var.new = None;
                        }
                    }
                }
                self.facts.vars[*slot] = value.var;
            }
            TStmt::StoreField { base, offset, field_ty, value, .. } => self.store_field(base, *offset, field_ty, value),
            TStmt::StoreIndex { base, index, elem_ty, is_slice, value, .. } => {
                self.walk(base, false);
                self.walk(index, false);
                let is_plain = *is_slice && base.ty.owned_elements(self.types.layouts).is_none();
                let given = self.eval(value);
                if self.holds_nodes(elem_ty) && !is_plain {
                    self.check_element(base, elem_ty, &given);
                }
                self.use_up(&given);
            }
            TStmt::Expr(value) => self.walk(value, true),
            TStmt::Prove { cond, .. } | TStmt::Assert { cond, .. } => self.walk(cond, true),
            TStmt::If { cond, then_body, else_body, .. } => {
                self.walk(cond, true);
                let before = self.facts.clone();
                self.block(then_body);
                let then = std::mem::replace(&mut self.facts, before);
                self.block(else_body.as_deref().unwrap_or_default());
                self.facts.join(then);
            }
            TStmt::While { cond, body, .. } => self.turns(stmt, |pass| {
                pass.walk(cond, true);
                pass.block(body);
            }),
            TStmt::For { init, cond, step, body, .. } => {
                init.iter().for_each(|part| self.stmt(part));
                self.turns(stmt, |pass| {
                    cond.iter().for_each(|e| pass.walk(e, true));
                    pass.block(body);
                    if !pass.facts.live {
                        pass.facts.clear();
                    }
                    step.iter().for_each(|part| pass.stmt(part));
                });
            }
            TStmt::Return { value, .. } => {
                if let Some(value) = value {
                    self.give_back(value);
                }
                self.facts.live = false;
            }
            TStmt::Break | TStmt::Continue => self.facts.live = false,
            TStmt::Arena { body, .. } | TStmt::Block(body) => self.block(body),
            TStmt::Defer { stmt, .. } => self.elsewhere(stmt, std::slice::from_ref(stmt)),
            TStmt::StateMachine { blocks, .. } => blocks.iter().for_each(|block| self.elsewhere(stmt, &block.stmts)),
            TStmt::ArenaDestroy { .. } | TStmt::DropPtr { .. } | TStmt::DropSlice { .. } => {}
        }
    }

    /// Goes through a loop until the facts at its start hold in every turn.
    fn turns(&mut self, whole: &TStmt, mut run: impl FnMut(&mut Self)) {
        let mut jumps = matches!(whole, TStmt::Defer { .. } | TStmt::StateMachine { .. });
        each_stmt_in(std::slice::from_ref(whole), &mut |stmt| jumps |= matches!(stmt, TStmt::Break | TStmt::Continue));
        for _ in 0..if jumps { 0 } else { 6 } {
            let start = self.facts.clone();
            run(self);
            self.facts.join(start.clone());
            if self.facts.vars == start.vars {
                return;
            }
        }
        let mut used = HashSet::new();
        each_expr_in(std::slice::from_ref(whole), &mut |e| {
            if let TExprKind::LoadLocal(slot) | TExprKind::Move { slot } = e.kind {
                used.insert(slot);
            }
        });
        each_stmt_in(std::slice::from_ref(whole), &mut |stmt| {
            if let TStmt::StoreLocal { slot, .. } = stmt {
                used.insert(*slot);
            }
        });
        self.facts.forget_loop(&used);
        let after = self.facts.clone();
        run(self);
        self.facts = after;
    }

    /// Statements that run at another time.
    fn elsewhere(&mut self, whole: &TStmt, stmts: &[TStmt]) {
        self.turns(whole, |pass| {
            pass.facts.clear();
            pass.block(stmts);
        });
    }

    fn store_field(&mut self, base: &TExpr, offset: usize, field_ty: &Type, value: &TExpr) {
        self.walk(base, false);
        let given = self.eval(value);
        let is_node = self.is_node(&base.ty);
        let owned = self.types.owns_field(&base.ty, offset);
        if is_node && owned && (self.holds_nodes(field_ty) || self.holds_elements(field_ty)) {
            self.check_link(base, &given);
        } else if is_node && self.is_node(field_ty) {
            self.check_plain(base, offset, &given);
        }
        // `n.next.prev = n` leads to `n` from behind it only.
        let object = self.facts.read(base, false, self.types);
        let from_behind = !owned && given.slot.is_some_and(|slot| object.var.front.iter().chain(&object.var.same).any(|p| *p == (slot, Vec::new())));
        if (self.holds_nodes(field_ty) || self.holds_elements(field_ty)) && !from_behind {
            match is_node && !owned {
                true => self.point_at(&given),
                false => self.use_up(&given),
            }
        }
        if is_node && !owned && object.slot.is_some() {
            if let Some(new) = object.slot.and_then(|slot| self.facts.vars[slot].new.as_mut()) {
                new.wrong.retain(|at| *at != offset);
                new.aims.retain(|(at, _)| *at != offset);
                if !given.var.null {
                    new.aims.push((offset, given.var.same.clone()));
                }
            }
        }
        let changed = place(&base.ty, offset);
        let whole = matches!(field_ty, Type::Struct(..));
        // The nodes in front of this one are others.
        let front = object.var.front;
        self.facts.forget(&|(root, fields)| {
            let mut places = fields.iter().enumerate().filter(|(_, field)| **field == changed);
            whole || places.any(|(at, _)| !front.contains(&(*root, fields[..at].to_vec())))
        });
        self.note_store(base, offset, given.slot);
    }

    /// The value, after everything in the expression has run.
    fn eval(&mut self, expr: &TExpr) -> Value {
        let mut value = self.value(expr);
        let calls = self.uses(expr, false);
        let writes = self.writes;
        value.var.forget(&|(_, fields)| calls.iter().any(|call| changes(writes, call, fields)));
        value
    }

    fn walk(&mut self, expr: &TExpr, whole: bool) {
        self.uses(expr, whole);
    }

    /// What the value is, before the expression runs.
    pub(super) fn value(&self, expr: &TExpr) -> Value {
        if let Some(from) = expr.taken_place() {
            let mut value = self.facts.read(from, true, self.types);
            value.slot = None;
            value.var.new = self.is_node(&from.ty).then(|| self.taken(&from.ty));
            return value;
        }
        let new = |new: New| Value { var: Var { new: Some(new), ..Var::default() }, slot: None };
        match &expr.kind {
            TExprKind::NullLit => Value { var: Var { null: true, ..Var::default() }, slot: None },
            TExprKind::Cast { expr, .. } => self.value(expr),
            TExprKind::NewStruct { .. } => new(self.literal(expr)),
            TExprKind::Move { slot } => {
                let place = TExpr { kind: TExprKind::LoadLocal(*slot), ..expr.clone() };
                self.facts.read(&place, false, self.types)
            }
            TExprKind::Call { callee_key, args, .. } if self.holds_nodes(&expr.ty) && !self.failed.results.contains(callee_key) => {
                let nodes = args.iter().filter(|arg| self.is_node(&arg.ty)).map(|arg| self.value(arg)).filter(|arg| !arg.var.null);
                let aims = nodes.map(|arg| (ANY, arg.var.same)).collect();
                new(New { aims, ..New::default() })
            }
            TExprKind::NewArray { .. } if self.holds_nodes(&expr.ty) || self.holds_elements(&expr.ty) => new(New::default()),
            TExprKind::IndexLoad { base, .. } => {
                let mut front = self.facts.read(base, false, self.types).var;
                front.front.extend(front.same);
                Value { var: Var { front: front.front, ..Var::default() }, slot: None }
            }
            _ => self.facts.read(expr, false, self.types),
        }
    }

    /// What the parts of the expression do. Returns its calls. A variable that
    /// is the `whole` expression counts too.
    fn uses(&mut self, expr: &TExpr, whole: bool) -> Vec<TExpr> {
        let mut own = expr.clone();
        settle_checks(&mut own);
        let expr = &own;
        // Variables that are only looked at.
        let mut looked: HashSet<*const TExpr> = HashSet::new();
        if !whole {
            look(&mut looked, expr);
        }
        let mut calls: Vec<TExpr> = Vec::new();
        let (mut used, mut taken) = (Vec::new(), Vec::new());
        let mut literals: Vec<&TExpr> = Vec::new();
        let nodes = collect(expr);
        for e in &nodes {
            match &e.kind {
                TExprKind::Binary { op: BinOp::Eq | BinOp::Neq, lhs, rhs, .. } => {
                    look(&mut looked, lhs);
                    look(&mut looked, rhs);
                }
                TExprKind::FieldLoad { base, .. } => look(&mut looked, base),
                TExprKind::NewStruct { .. } => literals.push(e),
                TExprKind::Call { .. } | TExprKind::CallIndirect { .. } if e.taken_place().is_none() => calls.push((*e).clone()),
                // A node that moves out of another one may still point at it.
                TExprKind::CallIndirect { args, .. } => {
                    args.iter().take(1).for_each(|from| look(&mut looked, from));
                    taken.extend(args.first().map(|from| self.value(from)).filter(|from| from.slot.is_none()));
                }
                _ => {}
            }
            if !looked.contains(&(*e as *const TExpr)) && self.may_lead_to_nodes(&e.ty) {
                let mut value = self.value(e);
                if matches!(e.kind, TExprKind::IndexLoad { .. }) {
                    // An element has no name, but it is in one of these.
                    value.var.same = value.var.front.clone();
                }
                used.push(value);
            }
        }
        literals.into_iter().for_each(|e| self.check_literal(e));
        for call in &calls {
            match &call.kind {
                TExprKind::Call { callee_key, args, .. } => self.note_args(callee_key, args),
                TExprKind::CallIndirect { args, .. } => {
                    args.iter().map(|arg| self.value(arg)).collect::<Vec<_>>().iter().for_each(|arg| self.use_up(arg));
                }
                _ => {}
            }
        }
        if !calls.is_empty() {
            self.facts.too_late(None);
        }
        used.iter().for_each(|value| self.use_up(value));
        taken.iter().for_each(|value| self.point_at(value));
        let writes = self.writes;
        self.facts.forget(&|(_, fields)| calls.iter().any(|call| changes(writes, call, fields)));
        calls
    }

    fn note_args(&mut self, callee: &str, args: &[TExpr]) {
        // An argument may lead into another one.
        let names: Vec<Names> = args.iter().map(|arg| self.value(arg).var).map(|var| &var.same | &var.front).collect();
        for (index, arg) in args.iter().enumerate().filter(|(_, arg)| self.holds_nodes(&arg.ty)).collect::<Vec<_>>() {
            let value = self.value(arg);
            let key = (callee.to_string(), index);
            let is_shared = |value: &Value, index: usize| {
                let others = names.iter().enumerate().filter(|(at, _)| *at != index);
                others.flat_map(|(_, names)| names).any(|path| Some(path.0) == value.slot && self.is_inside(path))
            };
            match &value.var.new {
                Some(new) if new.rests.is_empty() && !new.pointed && !is_shared(&value, index) => {
                    if !new.aims.is_empty() {
                        self.failed.aimed.insert(key);
                    }
                }
                _ if value.var.null => {}
                _ => _ = self.failed.given.insert(key),
            }
            self.use_up(&value);
        }
    }

    /// The value goes where others may see it.
    fn use_up(&mut self, value: &Value) {
        for slot in self.nodes_around(value) {
            self.facts.end(slot);
        }
    }

    /// The variables with the value, or with a node that owns it.
    fn nodes_around(&self, value: &Value) -> HashSet<usize> {
        value.var.same.iter().filter(|path| self.is_inside(path)).map(|(root, _)| *root).chain(value.slot).collect()
    }

    /// Is the object at this path in the variable? What a plain field of a new
    /// node leads to is not in that node.
    fn is_inside(&self, (_, fields): &Path) -> bool {
        fields.first().is_none_or(|(ty, at)| self.types.owns_field(&Type::Pointer(Box::new(ty.clone())), *at) || !self.is_node(&Type::Pointer(Box::new(ty.clone()))))
    }

    /// A plain field leads there now.
    fn point_at(&mut self, value: &Value) {
        for slot in self.nodes_around(value) {
            if let Some(new) = &mut self.facts.vars[slot].new {
                new.pointed = true;
            }
        }
        if value.slot.is_some() {
            // It must not go back to where it was: that may be behind the field.
            for var in self.facts.vars.iter_mut().filter(|var| meet(&var.same, &value.var.same)) {
                var.front.clear();
            }
        }
        if let Some(slot) = value.slot {
            self.facts.vars[slot].front.clear();
        }
    }

    fn give_back(&mut self, value: &TExpr) {
        let given = self.eval(value);
        if !self.holds_nodes(&value.ty) || given.var.null {
            return;
        }
        let params: Vec<_> = self.func.params.iter().map(|(_, slot, _)| (*slot, Vec::new())).collect();
        let is_known = |new: &New| !new.pointed && new.wrong.is_empty() && new.rests.is_empty() && new.aims.iter().all(|(_, aim)| params.iter().any(|param| aim.contains(param)));
        match &given.var.new {
            Some(new) if is_known(new) => {}
            _ => _ = self.failed.results.insert(self.func.key.clone()),
        }
    }
}

/// The expression and everything inside it, from the outside in.
/// A check of a precondition is over the parameters of the callee. This puts in
/// what they are here.
fn settle_checks(expr: &mut TExpr) {
    if let TExprKind::Call { args, runtime_requires, .. } = &mut expr.kind {
        runtime_requires.iter_mut().for_each(|(check, _)| substitute(check, args));
    }
    operands_mut(expr, &mut settle_checks);
}

fn collect(expr: &TExpr) -> Vec<&TExpr> {
    let mut out = Vec::new();
    each_expr(expr, &mut |e| out.push(e));
    out
}

fn look(looked: &mut HashSet<*const TExpr>, mut at: &TExpr) {
    looked.insert(at);
    while let TExprKind::Cast { expr, .. } = &at.kind {
        looked.insert(&**expr);
        at = expr;
    }
}

fn changes(writes: &Writes, call: &TExpr, fields: &[(Type, usize)]) -> bool {
    fields.iter().any(|(ty, at)| writes.in_itself(call, ty, *at))
}
