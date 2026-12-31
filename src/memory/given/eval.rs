//! Expressions.

use std::rc::Rc;

use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::{BinOp, Type};

use super::address;
use super::fault::{describe, Fault};
use super::parts::pointers;
use super::spot::Spot;
use super::value::{Dead, Ptr, Val};
use super::walk::Frame;

/// Parts of the names of objects that an expression creates. The offsets of
/// its own pointers come first.
pub(super) const OBJECT: usize = usize::MAX;
pub(super) const TEXT: usize = 1 << 32;
pub(super) const COPY: usize = 1 << 33;

impl<'a> Frame<'a, '_> {
    /// The value of an expression, after everything that it does.
    pub(super) fn expr(&mut self, expr: &'a TExpr) -> Result<Val, Fault> {
        let val = self.value(expr)?;
        match self.pass.takes.get(&address(expr)).copied() {
            Some(freed) => {
                let val = self.give(val, expr, freed)?;
                if freed {
                    self.empty_field(expr);
                }
                Ok(val)
            }
            None => Ok(val),
        }
    }

    fn value(&mut self, expr: &'a TExpr) -> Result<Val, Fault> {
        match &expr.kind {
            TExprKind::LoadLocal(slot) => {
                self.name_parts(*slot);
                Ok(self.state.slots.get(slot).cloned().unwrap_or_default())
            }
            TExprKind::Move { slot } => {
                self.name_parts(*slot);
                Ok(self.state.slots.remove(slot).unwrap_or_default())
            }
            TExprKind::FieldLoad { base, offset, .. } => {
                let spot = self.field_spot(base, *offset)?;
                Ok(self.read(spot, expr))
            }
            TExprKind::IndexLoad { base, index, .. } => {
                let spot = self.element_spot(base, index)?;
                Ok(self.read(spot, expr))
            }
            TExprKind::Cast { expr: inner, to_ty, .. } => {
                let val = self.expr(inner)?;
                let is_number = !self.pass.types.tracks(&inner.ty) && !matches!(inner.kind, TExprKind::NullLit | TExprKind::IntLit(0));
                match self.pass.types.tracks(to_ty) {
                    true if is_number && inner.ty != Type::Null => Ok(self.foreign(expr)),
                    true => Ok(val),
                    false => Ok(Val::default()),
                }
            }
            TExprKind::Unary { expr: inner, .. } => self.expr(inner).map(|_| Val::default()),
            TExprKind::Binary { op, lhs, rhs, .. } => self.binary(*op, lhs, rhs, expr),
            TExprKind::Call { .. } => self.call(expr),
            TExprKind::CallIndirect { args, .. } => {
                if let Some(place) = expr.taken_place() {
                    return self.empty(place, &args[0]);
                }
                self.call(expr)
            }
            TExprKind::BuiltinPrint { args, .. } => {
                self.read_all(args.iter())?;
                Ok(Val::default())
            }
            TExprKind::StrBuild { parts, .. } => {
                self.read_all(parts.iter())?;
                Ok(Val::of(self.create(expr, OBJECT)))
            }
            TExprKind::BuiltinFree { ptr_expr, .. } => self.expr(ptr_expr).map(|_| Val::default()),
            TExprKind::SliceLen { slice } | TExprKind::StrLen { expr: slice } => {
                let val = self.expr(slice)?;
                self.check_live(&val.ptr(), slice)?;
                Ok(Val::default())
            }
            TExprKind::SlicePtr { slice } => self.expr(slice),
            TExprKind::NewArray { len, .. } | TExprKind::MakeSlice { len, .. } => {
                self.expr(len)?;
                Ok(Val::of(self.create_array(expr)))
            }
            TExprKind::ArrayLit { elem_ty, elems, .. } => {
                self.hold_all(elems.iter())?;
                let array = self.create_array(expr);
                let held = self.state.pending.split_off(self.state.pending.len() - elems.len());
                self.state.pending.push(Val::of(array.clone()));
                for elem in held {
                    self.put(Spot::Behind { base: array.clone(), offset: 0, element: Some(None) }, elem_ty, elem);
                }
                Ok(self.state.pending.pop().expect("just pushed"))
            }
            TExprKind::NewStruct { field_inits, .. } => self.new_struct(expr, field_inits),
            // The constant elements of an array.
            TExprKind::FuncRef { .. } if self.pass.types.tracks(&expr.ty) => Ok(self.foreign(expr)),
            TExprKind::IntLit(_)
            | TExprKind::EncodedInt(_)
            | TExprKind::FloatLit(_)
            | TExprKind::BoolLit(_)
            | TExprKind::StrLit(_)
            | TExprKind::EncryptedStr { .. }
            | TExprKind::NullLit
            | TExprKind::FuncRef { .. } => Ok(Val::default()),
        }
    }

    fn new_struct(&mut self, expr: &'a TExpr, inits: &'a [(usize, Type, TExpr)]) -> Result<Val, Fault> {
        self.hold_all(inits.iter().map(|(_, _, init)| init))?;
        if self.is_inline(&expr.ty) {
            let mut out = Val::default();
            for ((at, _, _), val) in inits.iter().zip(self.state.pending.split_off(self.state.pending.len() - inits.len())) {
                val.0.iter().for_each(|(rel, ptr)| out.add(at + rel, ptr));
            }
            return Ok(out);
        }
        let object = self.create(expr, OBJECT);
        let vals = self.state.pending.split_off(self.state.pending.len() - inits.len());
        self.state.pending.push(Val::of(object.clone()));
        for ((at, ty, init), mut val) in inits.iter().zip(vals) {
            if self.pass.types.owns_field(&expr.ty, *at) {
                self.own_text(&mut val, ty, init);
            }
            self.put(Spot::Behind { base: object.clone(), offset: *at, element: None }, ty, val);
        }
        Ok(self.state.pending.pop().expect("just pushed"))
    }

    /// An own field gets a copy of a string that has another owner. If the
    /// string moves there, nothing else leads to it.
    pub(super) fn own_text(&mut self, val: &mut Val, ty: &Type, from: &TExpr) {
        if *ty == Type::Str && !val.ptr().is_null() && val.ptr().dead.is_none() {
            *val = Val::of(self.create(from, TEXT));
        }
    }

    fn create_array(&mut self, expr: &TExpr) -> Ptr {
        let array = self.create(expr, OBJECT);
        self.state.heap.groups.insert(array.key);
        array
    }

    /// Memory that this program did not make.
    pub(super) fn foreign(&mut self, expr: &TExpr) -> Val {
        let mut out = Val::default();
        for (at, _) in pointers(self.pass.types, &expr.ty) {
            let mut ptr = self.create(expr, COPY + at);
            // Nobody knows what it leads to.
            (ptr.above, ptr.apart) = Default::default();
            self.state.heap.foreign.insert(ptr.key);
            ptr.places.insert(super::heap::Heap::unknown(ptr.key));
            out.add(at, &ptr);
        }
        out
    }

    /// `move a.b`: the field is null then.
    fn empty(&mut self, place: &'a TExpr, whole: &'a TExpr) -> Result<Val, Fault> {
        let val = self.expr(place)?;
        self.state.pending.push(val);
        let spot = match (&whole.kind, self.last_base.clone()) {
            (TExprKind::FieldLoad { base, offset, .. }, Some(object)) if !self.is_inline(&base.ty) => {
                Some(Spot::Behind { base: object, offset: *offset, element: None })
            }
            (TExprKind::FieldLoad { base, offset, .. }, _) if self.is_inline(&base.ty) => match self.spot(base)? {
                Spot::Local(slot, at) => Some(Spot::Local(slot, at + offset)),
                Spot::Behind { base, offset: at, element } => Some(Spot::Behind { base, offset: at + offset, element }),
                Spot::Value(..) => None,
            },
            _ => None,
        };
        if let Some(spot) = spot {
            self.put(spot, &whole.ty, Val::default());
        }
        Ok(self.state.pending.pop().expect("just pushed"))
    }

    fn binary(&mut self, op: BinOp, lhs: &'a TExpr, rhs: &'a TExpr, expr: &TExpr) -> Result<Val, Fault> {
        let left = self.expr(lhs)?;
        if matches!(op, BinOp::And | BinOp::Or) {
            // The right side does not always run.
            let before = self.state.clone();
            self.refine(lhs, op == BinOp::And);
            self.expr(rhs)?;
            self.state.join(before);
            return Ok(Val::default());
        }
        self.state.pending.push(left);
        let right = self.expr(rhs)?;
        let left = self.state.pending.pop().unwrap_or_default();
        let is_null = |expr: &TExpr| matches!(expr.kind, TExprKind::NullLit);
        if (lhs.ty == Type::Str || rhs.ty == Type::Str) && !is_null(lhs) && !is_null(rhs) {
            self.check_live(&left.ptr(), lhs)?;
            self.check_live(&right.ptr(), rhs)?;
        }
        Ok(if self.pass.types.tracks(&expr.ty) { left.join(&right) } else { Val::default() })
    }

    /// Evaluates the operands and leaves them in `pending`.
    pub(super) fn hold_all(&mut self, exprs: impl Iterator<Item = &'a TExpr>) -> Result<(), Fault> {
        for expr in exprs {
            let val = self.expr(expr)?;
            self.state.pending.push(val);
        }
        Ok(())
    }

    /// Something reads the memory of all these values.
    fn read_all(&mut self, exprs: impl Iterator<Item = &'a TExpr> + Clone) -> Result<(), Fault> {
        self.hold_all(exprs.clone())?;
        let exprs: Vec<&TExpr> = exprs.collect();
        for (val, expr) in self.state.pending.split_off(self.state.pending.len() - exprs.len()).iter().zip(exprs) {
            val.ptrs().try_for_each(|ptr| self.check_live(ptr, expr))?;
        }
        Ok(())
    }

    pub(super) fn check_live(&self, ptr: &Ptr, expr: &TExpr) -> Result<(), Fault> {
        match &ptr.dead {
            Some(dead) if self.state.live => Err(self.fault(dead.clone(), expr)),
            _ => Ok(()),
        }
    }

    pub(super) fn fault(&self, dead: Rc<Dead>, expr: &TExpr) -> Fault {
        let what = describe(self.pass.types, self.code, expr);
        Fault { func: self.func, span: expr.span, what, dead, again: None }
    }
}
