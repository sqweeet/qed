//! Places that hold values: variables, fields and elements.

use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::Type;

use super::address;
use super::fault::Fault;
use super::names::Name;
use super::parts::pointers;
use super::value::{Ptr, Val};
use super::walk::Frame;

/// The variable with the number of an element, if it is one.
pub(super) type Index = Option<usize>;

pub(super) enum Spot {
    /// A part of a struct in a variable.
    Local(usize, usize),
    /// A part of an object, or of one of the elements behind the pointer.
    Behind { base: Ptr, offset: usize, element: Option<Index> },
    /// A part of a value that no place holds.
    Value(Val, usize),
}

impl<'a> Frame<'a, '_> {
    pub(super) fn is_inline(&self, ty: &Type) -> bool {
        ty.is_value_aggregate(self.pass.types.layouts)
    }

    /// Where a struct or an enum is.
    pub(super) fn spot(&mut self, expr: &'a TExpr) -> Result<Spot, Fault> {
        match &expr.kind {
            TExprKind::LoadLocal(slot) => Ok(Spot::Local(*slot, 0)),
            TExprKind::FieldLoad { base, offset, .. } => self.field_spot(base, *offset),
            TExprKind::IndexLoad { base, index, .. } => self.element_spot(base, index),
            _ => Ok(Spot::Value(self.expr(expr)?, 0)),
        }
    }

    pub(super) fn field_spot(&mut self, base: &'a TExpr, offset: usize) -> Result<Spot, Fault> {
        if self.is_inline(&base.ty) {
            return Ok(match self.spot(base)? {
                Spot::Local(slot, at) => Spot::Local(slot, at + offset),
                Spot::Behind { base, offset: at, element } => Spot::Behind { base, offset: at + offset, element },
                Spot::Value(val, at) => Spot::Value(val, at + offset),
            });
        }
        let from = self.expr(base)?.ptr();
        self.check_live(&from, base)?;
        Ok(Spot::Behind { base: from, offset, element: None })
    }

    pub(super) fn element_spot(&mut self, base: &'a TExpr, index: &'a TExpr) -> Result<Spot, Fault> {
        let from = self.expr(base)?;
        self.state.pending.push(from);
        self.expr(index)?;
        let number = if let TExprKind::LoadLocal(slot) = index.kind { Some(slot) } else { None };
        let from = self.state.pending.pop().unwrap_or_default().ptr();
        self.check_live(&from, base)?;
        Ok(Spot::Behind { base: from, offset: 0, element: Some(number) })
    }

    /// The value there. `expr` is what reads it.
    pub(super) fn read(&mut self, spot: Spot, expr: &TExpr) -> Val {
        let size = expr.ty.size_bytes_with(self.pass.types.layouts);
        match spot {
            Spot::Local(slot, offset) => {
                self.name_parts(slot);
                self.state.slots.get(&slot).map(|val| val.part(offset, offset + size)).unwrap_or_default()
            }
            Spot::Value(val, offset) => val.part(offset, offset + size),
            Spot::Behind { base, offset, element } => {
                let index = element.flatten();
                let mut out = Val::default();
                for (at, ty) in pointers(self.pass.types, &expr.ty) {
                    out.add(at, &self.state.load(&base, offset + at, self.pass.types.id(&ty), index));
                }
                self.name(&mut out, address(expr));
                if let Some(slot) = index {
                    let ptrs = out.0.iter();
                    ptrs.for_each(|(at, ptr)| self.state.steps.note_load(ptr.key, base.key, offset + at, slot));
                }
                self.last_base = Some(base);
                out
            }
        }
    }

    /// `spot = value`.
    pub(super) fn write(&mut self, spot: Spot, ty: &Type, value: &'a TExpr) -> Result<(), Fault> {
        match spot {
            Spot::Local(slot, offset) => {
                let val = self.expr(value)?;
                self.put(Spot::Local(slot, offset), ty, val);
            }
            Spot::Behind { base, offset, element } => {
                self.state.pending.push(Val::of(base));
                let val = self.expr(value)?;
                let base = self.state.pending.pop().unwrap_or_default().ptr();
                self.put(Spot::Behind { base, offset, element }, ty, val);
            }
            Spot::Value(..) => {
                self.expr(value)?;
            }
        }
        Ok(())
    }

    pub(super) fn put(&mut self, spot: Spot, ty: &Type, val: Val) {
        match spot {
            Spot::Local(slot, offset) => {
                let end = offset + ty.size_bytes_with(self.pass.types.layouts);
                self.state.slots.entry(slot).or_default().set_part(offset, end, val);
            }
            Spot::Behind { base, offset, element } => {
                self.state.pending.push(val);
                for (at, _) in pointers(self.pass.types, ty) {
                    let val = self.state.pending.last().expect("just pushed");
                    let part = val.0.iter().find(|(o, _)| *o == at).map(|(_, ptr)| ptr.clone()).unwrap_or_default();
                    self.store(&base, offset + at, &part, element.is_some());
                }
                self.state.pending.pop();
            }
            Spot::Value(..) => {}
        }
    }

    /// Objects that an expression leads to get names.
    pub(super) fn name(&mut self, val: &mut Val, expr: usize) {
        for (at, ptr) in val.0.iter_mut().filter(|(_, ptr)| !ptr.tags.is_empty()) {
            let key = self.pass.names.get(self.func, Name::Expr(expr, *at));
            self.state.forget(key);
            ptr.forget(key);
            ptr.key = key;
        }
    }

    /// The same for a variable, whose objects had different names on the ways to
    /// this point.
    pub(super) fn name_parts(&mut self, slot: usize) {
        let Some(val) = self.state.slots.get(&slot) else { return };
        let unnamed = val.0.iter().filter(|(_, ptr)| ptr.key == 0 && !ptr.tags.is_empty());
        let parts: Vec<usize> = unnamed.map(|(at, _)| *at).collect();
        for part in parts {
            let key = self.pass.names.get(self.func, Name::Slot(slot, part));
            self.state.forget(key);
            let val = self.state.slots.get_mut(&slot).expect("just looked at");
            val.0.iter_mut().filter(|(at, _)| *at == part).for_each(|(_, ptr)| ptr.key = key);
        }
    }
}
