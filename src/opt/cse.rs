//! Local value numbering on straight-line integer code. Only computations
//! over scalar locals enter the table. A buffer or field store can reuse its
//! RHS, but no load from memory is forwarded past a possible aliasing store.

use std::collections::HashMap;

use crate::sema::ir::{TExpr, TExprKind, TFunction, TStmt};
use crate::syntax::ast::{BinOp, Type, UnaryOp};

type Id = usize;

#[derive(PartialEq, Eq, Hash)]
enum Op {
    Input(usize),
    Int(i64),
    Bool(bool),
    Unary(UnaryOp, Id),
    Cast(Id),
    Binary(BinOp, Id, Id),
}

#[derive(Default)]
struct Value {
    uses: usize,
    cost: usize,
    // An existing local or a fresh temporary holding this exact value.
    home: Option<usize>,
}

#[derive(Default)]
struct Block {
    ids: HashMap<(Type, Op), Id>,
    values: Vec<Value>,
    locals: HashMap<usize, Id>,
    // Preorder per occurrence preserves source order even when interning
    // commutative operations in a canonical operand order.
    order: Vec<(Id, usize)>,
    cursor: usize,
}

impl Block {
    fn number(&mut self, expr: &TExpr) -> Id {
        let start = self.order.len();
        self.order.push((0, 0));
        let (op, weight) = match &expr.kind {
            TExprKind::IntLit(n) => (Op::Int(*n), 0),
            TExprKind::BoolLit(b) => (Op::Bool(*b), 0),
            TExprKind::LoadLocal(s) => {
                if let Some(&id) = self.locals.get(s) {
                    self.order[start] = (id, start + 1);
                    return id;
                }
                (Op::Input(*s), 0)
            }
            TExprKind::Cast { expr, .. } => (Op::Cast(self.number(expr)), 1),
            TExprKind::Unary { op, expr } => (Op::Unary(*op, self.number(expr)), 1),
            TExprKind::Binary { op, lhs, rhs, .. } => {
                let mut a = self.number(lhs);
                let mut b = self.number(rhs);
                if a > b && matches!(op, BinOp::Add | BinOp::Mul | BinOp::BitAnd |
                    BinOp::BitOr | BinOp::BitXor | BinOp::Eq | BinOp::Neq)
                {
                    std::mem::swap(&mut a, &mut b);
                }
                (Op::Binary(*op, a, b), if *op == BinOp::Mul { 2 } else { 1 })
            }
            _ => unreachable!(),
        };

        // Count edges in the value graph, not the expanded expression tree.
        // Reusing a large expression need not create temps for its children.
        let entry = self.ids.entry((expr.ty.clone(), op));
        let id = *entry.or_insert_with_key(|(_, op)| {
            let mut cost = weight;
            let mut consume = |id: Id| {
                self.values[id].uses += 1;
                cost += self.values[id].cost;
            };
            match *op {
                Op::Unary(_, a) | Op::Cast(a) => consume(a),
                Op::Binary(_, a, b) => { consume(a); consume(b); }
                _ => {}
            }
            self.values.push(Value { cost: cost.min(4), ..Value::default() });
            self.values.len() - 1
        });
        self.order[start] = (id, self.order.len());
        id
    }

    fn rewrite(&mut self, expr: &mut TExpr, root: bool, out: &mut Output) -> Id {
        let (id, end) = self.order[self.cursor];
        self.cursor += 1;
        if self.cursor == end {
            return id;
        }
        if let Some(slot) = self.values[id].home {
            expr.kind = TExprKind::LoadLocal(slot);
            self.cursor = end;
            return id;
        }
        match &mut expr.kind {
            TExprKind::Unary { expr, .. } | TExprKind::Cast { expr, .. } => {
                self.rewrite(expr, false, out);
            }
            TExprKind::Binary { lhs, rhs, .. } => {
                self.rewrite(lhs, false, out);
                self.rewrite(rhs, false, out);
            }
            _ => unreachable!(),
        }
        let v = &mut self.values[id];
        if !root && v.uses > 1 && v.cost >= 2 && out.budget > 0 {
            let slot = out.types.len();
            out.types.push(expr.ty.clone());
            out.names.push(format!("__cse_{slot}"));
            let span = expr.span;
            let kind = std::mem::replace(&mut expr.kind, TExprKind::LoadLocal(slot));
            let value = TExpr { kind, ty: expr.ty.clone(), span };
            out.stmts.push(TStmt::StoreLocal { slot, value, span });
            out.budget -= 1;
            v.home = Some(slot);
        }
        id
    }
}

fn eligible(e: &TExpr) -> bool {
    if !matches!(e.ty, Type::Int | Type::U8 | Type::Narrow(_) | Type::Bool) {
        return false;
    }
    match &e.kind {
        TExprKind::LoadLocal(_) | TExprKind::IntLit(_) | TExprKind::BoolLit(_) => true,
        TExprKind::Unary { expr, .. } | TExprKind::Cast { expr, .. } => eligible(expr),
        TExprKind::Binary { op, lhs, rhs, check_div_zero: false } => {
            !matches!(op, BinOp::Div | BinOp::Mod | BinOp::And | BinOp::Or)
                && eligible(lhs) && eligible(rhs)
        }
        _ => false,
    }
}

fn rhs(stmt: &mut TStmt) -> Option<&mut TExpr> {
    match stmt {
        TStmt::StoreLocal { value, .. } | TStmt::Return { value: Some(value), .. } => Some(value),
        TStmt::StoreIndex { base, index, value, .. }
            if matches!(base.kind, TExprKind::LoadLocal(_)) && eligible(index) => Some(value),
        TStmt::StoreField { base, value, .. }
            if matches!(base.kind, TExprKind::LoadLocal(_)) => Some(value),
        _ => None,
    }
}

struct Output<'a> {
    types: &'a mut Vec<Type>,
    names: &'a mut Vec<String>,
    stmts: Vec<TStmt>,
    budget: usize,
}

impl Output<'_> {
    fn optimize(&mut self, stmts: &mut Vec<TStmt>) {
        let parent = std::mem::take(&mut self.stmts);
        let mut run = Vec::new();
        for mut stmt in std::mem::take(stmts) {
            if rhs(&mut stmt).is_some_and(|e| eligible(e)) {
                run.push(stmt);
                continue;
            }
            self.flush(&mut run);
            match &mut stmt {
                TStmt::If { then_body, else_body, .. } => {
                    self.optimize(then_body);
                    if let Some(b) = else_body { self.optimize(b); }
                }
                TStmt::For { body, .. } | TStmt::While { body, .. }
                | TStmt::Block(body) | TStmt::Arena { body, .. } => self.optimize(body),
                _ => {}
            }
            self.stmts.push(stmt);
        }
        self.flush(&mut run);
        *stmts = std::mem::replace(&mut self.stmts, parent);
    }

    fn flush(&mut self, run: &mut Vec<TStmt>) {
        if run.is_empty() { return; }
        let mut block = Block::default();
        for stmt in &mut *run {
            let id = block.number(rhs(stmt).unwrap());
            block.values[id].uses += 1;
            if let TStmt::StoreLocal { slot, .. } = stmt {
                block.locals.insert(*slot, id);
            }
        }
        if !block.values.iter().any(|v| v.uses > 1 && v.cost > 0) {
            self.stmts.append(run);
            return;
        }
        block.locals.clear();
        for mut stmt in run.drain(..) {
            let local = matches!(stmt, TStmt::StoreLocal { .. });
            let id = block.rewrite(rhs(&mut stmt).unwrap(), local, self);
            if let TStmt::StoreLocal { slot, .. } = stmt {
                if let Some(old) = block.locals.insert(slot, id) {
                    if block.values[old].home == Some(slot) {
                        block.values[old].home = None;
                    }
                }
                block.values[id].home.get_or_insert(slot);
            }
            self.stmts.push(stmt);
        }
        debug_assert_eq!(block.cursor, block.order.len());
    }
}

pub(super) fn eliminate(func: &mut TFunction) {
    Output {
        types: &mut func.slot_types,
        names: &mut func.slot_names,
        stmts: Vec::new(),
        budget: 8,
    }.optimize(&mut func.body);
}
