//! Element access through slices and raw pointers.
use crate::diagnostics::{CompileError, Span};
use crate::prover::checks::Check;
use crate::prover::linear::{Form, LinExpr};
use crate::prover::report::ObligationStatus;
use crate::syntax::ast::Type;

use super::obligation::Claim;
use super::{FnVerifier, SymState, SymVal};

impl FnVerifier<'_> {
    pub(super) fn access(
        &mut self,
        state: &mut SymState,
        base: &SymVal,
        index: &SymVal,
        elem: &Type,
        is_slice: bool,
        site: (Span, Check),
    ) -> Result<(), CompileError> {
        self.check_not_null(base, site.0)?;
        if self.in_contract {
            return Ok(());
        }
        let index = self.settle(index);
        if !is_slice {
            return self.raw_access(state, base, index, elem, site.0);
        }
        let goal = match (base, index) {
            (SymVal::Slice(len), Some(index)) => {
                Form::and(Form::non_negative(&index), Form::lt(&index, len))
            }
            _ => Form::Opaque,
        };
        self.oblige(state, goal, Claim::Bounds, site.0, site)
    }

    /// A raw pointer has no length at run time. If the allocation is visible
    /// here the access is proven like one of a slice, otherwise it is counted,
    /// so that the report does not claim more than was proven.
    fn raw_access(
        &mut self,
        state: &mut SymState,
        base: &SymVal,
        index: Option<LinExpr>,
        elem: &Type,
        span: Span,
    ) -> Result<(), CompileError> {
        if self.exits.is_some() {
            return Ok(());
        }
        let stride = self.elem_bytes(elem);
        if let (SymVal::Raw { bytes, exact }, Some(index)) = (base, index) {
            let end = index.scale(stride).and_then(|start| start.offset(stride));
            let below = end.map_or(Form::Opaque, |end| Form::le(&end, bytes));
            let goal = Form::and(Form::non_negative(&index), below);
            let title = ("raw bounds", "0 <= idx && idx < allocated");
            if self.proven(state, &goal) {
                self.record_as(title.0, title.1, span, ObligationStatus::Proven, None);
                return Ok(());
            }
            // A string may lie inside of a larger buffer.
            if *exact && self.proven(state, &goal.negate()) {
                self.record_as(title.0, title.1, span, ObligationStatus::Disproven, None);
                return Err(self
                    .error("E0405", span, "raw pointer access outside of its allocation")
                    .with_hint("keep the index in 0..n for `new T[n]`, or use a slice `new [T; n]`"));
            }
        }
        self.report.raw_accesses.insert((self.func.key.clone(), span.start));
        Ok(())
    }
}
