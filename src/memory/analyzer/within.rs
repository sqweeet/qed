//! Finds out that an object borrows from itself although its root has many
//! objects like it, for instance the elements of a `Vec`.

use crate::sema::ir::{TExpr, TExprKind};

use super::super::part::Within;
use super::super::types::TyId;
use super::super::value::{may_match, Held, Loan, Reach, Root};
use super::super::walk::direct_local;
use super::mapping::Args;
use super::parts::inside;
use super::{Analyzer, Res};

impl Analyzer<'_> {
    /// The callee stored `loan`, a borrow of argument `index`, in the argument
    /// or behind a plain pointer of it. If that object is a part of some root,
    /// the borrow stays inside this part. Returns None if that is not certain.
    pub(super) fn within_arg(&self, index: usize, offset: Option<usize>, loan: Loan, args: &Args) -> Option<(Root, Vec<Within>)> {
        let object = args.vals.get(index)?.single_loan()?;
        if object.reach != Reach::Inside || self.is_arena(object.root) {
            return None;
        }
        let part = |loan: Loan| Within { ty: object.ty, offset, loan: Loan { root: Root::Holder, ..loan } };
        if loan.reach.is_tied() {
            return Some((object.root, vec![part(loan)]));
        }
        // A pointer read from a plain field of the object, such as `list.tail`.
        let field = if loan.reach == Reach::Via { loan.field } else { None };
        let mut parts: Vec<Within> = self.plain_loans(&object, field, loan.ty)?.into_iter().map(part).collect();
        if parts.is_empty() {
            parts.push(part(inside(&loan)));
        }
        Some((object.root, parts))
    }

    /// The borrows of itself that `object` keeps in a plain field. The root may
    /// have many objects like it. None if some of them may be borrows of others.
    fn plain_loans(&self, object: &Loan, field: Option<usize>, ty: TyId) -> Option<Vec<Loan>> {
        let holder = self.state.root(object.root);
        let mut out = Vec::new();
        for held in holder.held.iter().filter(|h| h.is_own() && self.related(h.ty, ty)) {
            let within = held.within.filter(|w| w.ty == object.ty)?;
            if may_match(within.offset, field) {
                out.push(within.loan);
            }
        }
        Some(out)
    }

    /// `c.at = c.first` where `c` is one of many objects in its root: tells
    /// where in `c` the value points. Empty if that is not known.
    pub(super) fn own_loans(&self, object: &Res, value: &TExpr) -> Vec<Loan> {
        let (Some(slot), Some(place)) = (direct_local(&object.expr), object.val.single_loan()) else { return Vec::new() };
        if place.reach != Reach::Inside || self.is_arena(place.root) {
            return Vec::new();
        }
        self.path_loans(slot, &place, value).unwrap_or_default()
    }

    fn path_loans(&self, slot: usize, object: &Loan, value: &TExpr) -> Option<Vec<Loan>> {
        let types = self.ctx.types;
        let ty = types.id(&value.ty);
        match &value.kind {
            TExprKind::Cast { expr, .. } => self.path_loans(slot, object, expr),
            TExprKind::LoadLocal(other) => {
                (*other == slot).then(|| vec![Loan::new(Root::Holder, Reach::Whole, object.ty, None)])
            }
            TExprKind::IndexLoad { base, .. } if base.ty.owned_elements(types.layouts).is_some() => {
                let from = self.path_loans(slot, object, base)?;
                Some(from.iter().map(|l| l.part(None, ty)).collect())
            }
            TExprKind::FieldLoad { base, offset, .. } if !types.is_aggregate(&base.ty) => {
                let from = self.path_loans(slot, object, base)?;
                if types.owns_field(&base.ty, *offset) {
                    return Some(from.iter().map(|l| l.part(Some(*offset), ty)).collect());
                }
                let is_direct = from.iter().all(|l| l.reach == Reach::Whole);
                let known = self.plain_loans(object, Some(*offset), ty).filter(|_| is_direct)?;
                (!known.is_empty()).then_some(known)
            }
            _ => None,
        }
    }
}

/// What a borrow of the holder itself turns into when the holder, of type
/// `ty`, becomes a part of another object.
pub(super) fn within(entry: &Held, ty: TyId) -> Option<Within> {
    let loan = entry.loan.filter(|l| entry.is_own() && l.reach.is_tied());
    entry.within.or(loan.map(|loan| Within { ty, offset: entry.offset, loan }))
}
