//! Where a plain pointer of a local may lead.
//!
//! `held` lists the borrows that the analysis saw being stored. A pointer of
//! unknown origin is not there: the result of an `extern` function, or an
//! object that moved into a plain field and has no owner now. As long as none
//! went into a local object, its other plain fields hold null.

use crate::diagnostics::CompileError;
use crate::sema::ir::TExpr;
use crate::syntax::ast::Type;

use super::super::summary::Summary;
use super::super::types::{TyId, ANY, UNKNOWN};
use super::super::value::{Held, Loan, Root, Val};
use super::super::walk::direct_local;
use super::mapping::Args;
use super::Analyzer;

impl Analyzer<'_> {
    /// Does the analysis know everything that the plain pointers in this value,
    /// and in the objects it leads to, may point at?
    pub(super) fn is_known(&self, val: &Val, ty: &Type) -> bool {
        *ty == Type::Str
            || !self.ctx.types.tracks(ty)
            || val.known && !val.raw && val.loans.iter().all(|l| self.state.root(l.root).known)
    }

    /// `value` is stored in `object` or in a part of it.
    pub(super) fn note_origin(&mut self, object: &Val, value: &Val, ty: &Type) {
        if !self.is_known(value, ty) {
            self.forget_origins(object);
        }
    }

    pub(super) fn forget_origins(&mut self, object: &Val) {
        for loan in &object.loans {
            if self.state.root(loan.root).known {
                self.state.root_mut(loan.root).known = false;
            }
        }
    }

    /// The object is behind a plain field of a local that has only known
    /// pointers, and none of them leads there: the field is null.
    pub(super) fn is_null_field(&self, object: &Val) -> bool {
        !object.raw && !object.loans.is_empty() && object.loans.iter().all(|l| self.is_nowhere(l))
    }

    /// The same for one of the places where a pointer may lead.
    pub(super) fn is_nowhere(&self, loan: &Loan) -> bool {
        !loan.reach.is_tied() && matches!(loan.root, Root::Slot(_)) && self.state.root(loan.root).known
    }

    /// The object may be stored to although nobody knows how long it lives. It
    /// has a borrow that something behind the same local has already. Nobody
    /// else can find it there, unless another object may lead to one of unknown
    /// origin with a fitting type.
    pub(super) fn stays_behind(&self, object: &Val, entry: &Held) -> bool {
        let types = self.ctx.types;
        let leads_to = |root: Root, target: &Loan| {
            let goals = types.pointers_in(if target.ty == UNKNOWN { ANY } else { target.ty });
            let is_goal = |ty: TyId| ty == target.ty || goals.contains(&ty);
            goals.contains(&ANY) || self.type_of(root).is_none_or(|ty| types.may_lead_to(types.id(ty), is_goal))
        };
        // Other places are known to end in time, and the types rule out some.
        let is_loose = |l: &&Loan| !l.reach.is_tied() && matches!(l.root, Root::Slot(_));
        let targets: Vec<&Loan> = object.loans.iter().filter(is_loose).filter(|l| !self.is_nowhere(l) && leads_to(l.root, l)).collect();
        let Some(first) = targets.first() else {
            return !object.loans.iter().all(|l| is_loose(&l) && !self.is_nowhere(l));
        };
        if object.raw || targets.iter().any(|l| l.root != first.root) {
            return false;
        }
        let own = |l: Loan| if l.root == first.root { Loan { root: Root::Holder, ..l } } else { l };
        let same = |h: &Held| h.loan.map(own) == entry.loan.map(own) && h.ty == entry.ty;
        let is_there = |h: &Held| same(h) && h.dead.is_some() == entry.dead.is_some();
        if !self.state.root(first.root).held.iter().any(is_there) {
            return false;
        }
        let mut others = self.state.roots().filter(|(root, val)| {
            *root != first.root && (matches!(root, Root::Param(_)) || !val.known || val.raw)
        });
        !others.any(|(root, _)| targets.iter().any(|l| leads_to(root, l)))
    }

    /// `target` is what a plain pointer of an `own` parameter leads to, and
    /// `loan` a part of the same parameter. The caller checks that the pointer
    /// does not leave the object, see `check_links`.
    pub(super) fn is_behind_itself(&self, target: &Loan, loan: &Loan) -> bool {
        matches!((target.root, loan.root), (Root::Param(_), Root::Slot(_)))
            && !target.reach.is_tied()
            && self.origin(loan.root) == target.root
            && self.state.root(loan.root).known
    }

    pub(super) fn check_links(&mut self, source: &TExpr, val: &Val, callee: &str) -> Result<(), CompileError> {
        let text = self.ctx.types.id(&Type::Str);
        let param = direct_local(source).and_then(|slot| self.func.params.iter().position(|p| p.1 == slot));
        let is_caller = |l: &Loan| l.ty == UNKNOWN && param.is_some_and(|index| l.root == Root::Param(index));
        let stays = |h: &Held| h.is_own() || h.ty == text || h.loan.as_ref().is_some_and(is_caller);
        if !self.is_known(val, &source.ty) || !val.held.iter().all(stays) {
            return Err(self.links_error(source, callee));
        }
        if let Some(index) = param {
            self.summary.params[index].links = true;
        }
        Ok(())
    }

    /// An `extern` function may store any pointer in the objects it gets.
    pub(super) fn call_unknown(&mut self, sources: &[&TExpr], vals: &[Val]) {
        for (source, val) in sources.iter().zip(vals) {
            self.note_raw(val);
            if source.ty != Type::Str {
                self.forget_origins(val);
            }
        }
    }

    /// The callee may store what one argument brings along in all of the others.
    pub(super) fn call_origins(&mut self, summary: &Summary, args: &Args) -> bool {
        let known = args.sources.iter().zip(&args.vals).all(|(source, val)| self.is_known(val, &source.ty));
        for (val, effect) in args.vals.iter().zip(&summary.params) {
            if !known || effect.hides {
                self.forget_origins(val);
            }
        }
        known
    }
}
