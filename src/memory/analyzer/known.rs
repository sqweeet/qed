//! Where a plain pointer of a local may lead.
//!
//! `held` lists the borrows that the analysis saw being stored. A pointer of
//! unknown origin is not there: the result of an `extern` function, or an
//! object that moved into a plain field and has no owner now. As long as none
//! went into a local object, its other plain fields hold null.

use crate::sema::ir::TExpr;
use crate::syntax::ast::Type;

use super::super::summary::Summary;
use super::super::value::{Loan, Root, Val};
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
        let is_plain = |l: &Loan| !l.reach.is_tied() && matches!(l.root, Root::Slot(_)) && self.state.root(l.root).known;
        !object.raw && !object.loans.is_empty() && object.loans.iter().all(is_plain)
    }

    /// An `extern` function may store any pointer in the objects it gets.
    pub(super) fn call_unknown(&mut self, sources: &[&TExpr], vals: &[Val]) {
        for (source, val) in sources.iter().zip(vals) {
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
