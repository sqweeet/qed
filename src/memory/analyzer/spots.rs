//! Stores into plain fields that replace what was there, also when the object
//! is only a part of its root.

use crate::sema::ir::{TExpr, TExprKind};

use super::super::spot::{Fresh, Spot};
use super::super::types::TyId;
use super::super::value::{Held, Loan, Reach, Root, Val};
use super::super::walk::direct_local;
use super::losses::only_object;
use super::Analyzer;

impl Analyzer<'_> {
    /// The plain field of `object` has got a new value: the borrow that was
    /// there is gone, and it does not matter what this object lost before. The
    /// others like it are not affected.
    pub(super) fn refresh(&mut self, object: &Val, offset: usize) {
        for loan in object.tied().filter(|l| only_object(object, l) != 0) {
            let stored = |h: &Held| h.at == Some(Spot { ty: loan.ty, offset, object: object.id });
            let lost = |h: &Held| {
                h.only == object.id && h.within.is_some_and(|w| w.ty == loan.ty && w.offset == Some(offset))
            };
            self.drop_held(loan.root, |h| stored(h) || lost(h));
        }
        let Some((loan, field)) = self.only_one(object) else { return };
        self.drop_held(loan.root, |h| {
            h.offset == Some(field) && h.at.is_some_and(|at| (at.ty, at.offset) == (loan.ty, offset))
        });
        if let Root::Param(param) = loan.root {
            self.state.replaced.insert(Fresh { param, part: Some((field, loan.ty)), offset });
        }
    }

    /// The callee gave this field a new value.
    pub(super) fn refresh_arg(&mut self, fresh: Fresh, arg: &Val, source: &TExpr) {
        let Some((field, ty)) = fresh.part else { return self.refresh(arg, fresh.offset) };
        let known = self.ctx.types.is_only_one(&source.ty, field, ty);
        let loans = arg.loans.iter().map(|l| l.part(Some(field), ty)).collect();
        let part = Val { id: if known { arg.id } else { 0 }, raw: arg.raw, ..Val::borrowed(loans) };
        self.refresh(&part, fresh.offset);
    }

    pub(super) fn drop_held(&mut self, root: Root, is_old: impl Fn(&Held) -> bool) {
        if self.state.root(root).held.iter().any(&is_old) {
            self.state.root_mut(root).held.retain(|h| !is_old(h));
        }
    }

    /// The object is the only one of its type behind one field of its root.
    fn only_one(&self, object: &Val) -> Option<(Loan, usize)> {
        let loan = object.single_loan().filter(|l| l.reach == Reach::Inside && !object.raw)?;
        let field = loan.field.filter(|_| !self.is_arena(loan.root))?;
        let is_only = self.ctx.types.is_only_one(self.type_of(loan.root)?, field, loan.ty);
        is_only.then_some((loan, field))
    }

    /// Did a plain field inside a parameter get a new value in this function?
    pub(super) fn is_fresh(&self, object: &Loan, offset: Option<usize>) -> bool {
        let (Root::Param(param), Some(offset)) = (object.root, offset) else { return false };
        let part = object.field.map(|field| (field, object.ty));
        object.reach == Reach::Inside && part.is_some() && self.state.replaced.contains(&Fresh { param, part, offset })
    }

    /// `a.ui` is the only object of its type inside `a`, so the id of `a` tells
    /// which one it is.
    pub(super) fn known_part(&self, object: &TExpr, val: &Val) -> Val {
        let id = self.owner_id(object).unwrap_or(val.id);
        Val { id, ..val.clone() }
    }

    fn owner_id(&self, object: &TExpr) -> Option<u32> {
        let types = self.ctx.types;
        let (mut at, mut field) = (object, None);
        while let TExprKind::FieldLoad { base, offset, .. } = &at.kind {
            (at, field) = (base, Some(*offset).filter(|f| types.owns_field(&base.ty, *f)));
            field?;
        }
        let owner = self.state.slot(direct_local(at)?);
        let is_part = owner.id != 0 && owner.single_loan()?.reach == Reach::Inside;
        (is_part && types.is_only_one(&at.ty, field?, types.id(&object.ty))).then_some(owner.id)
    }

    /// Where an entry is after it was stored in the object at `target`.
    pub(super) fn spot_at(&self, target: &Loan, entry: &Held, object: u32) -> Option<Spot> {
        let types = self.ctx.types;
        let spot = types.spot_in(entry, target.ty).filter(|_| target.reach == Reach::Inside);
        let Some(spot) = spot else { return entry.at };
        let holder = |ty: TyId| types.name(ty);
        let is_known = entry.at.is_none()
            || entry.offset.is_some_and(|field| types.is_only_one(&holder(target.ty), field, spot.ty));
        Some(Spot { object: if is_known { object } else { 0 }, ..spot })
    }
}
