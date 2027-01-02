//! What a contract does itself: its divisions, indexes, allocations, casts and
//! calls. The value of a contract alone does not tell about them, so a check
//! that goes away because `64 / x == 64 / x` always holds needs `x != 0` too.
use crate::diagnostics::{CompileError, Span};
use crate::prover::checks::{Check, Checks};
use crate::prover::linear::Form;
use crate::prover::replay::Site;
use crate::prover::report::ObligationStatus;
use crate::prover::VerifyMode;
use crate::sema::ir::{TContract, TFuncRef};
use crate::syntax::ast::Type;

use super::claim::Claim;
use super::obligation::PRESERVED;
use super::{FnVerifier, SymState};

/// Contracts of calls inside of contracts are followed this deep.
const DEPTH: usize = 4;

/// The contract whose own operations are being verified. Errors are about the
/// place that has to keep it: its text may belong to another file.
pub(super) struct Inside<'a> {
    pub span: Span,
    /// The check that fails if one of the operations does.
    pub site: Site,
    pub claim: String,
    /// The function whose variables the state is about, if it is not the one
    /// that is being verified.
    pub callee: Option<&'a TFuncRef>,
    depth: usize,
}

impl<'a> FnVerifier<'a> {
    /// `oblige` for a contract whose variables have the values in `state`. The
    /// check goes away only if nothing in the contract can fail either.
    pub(super) fn oblige_contract(
        &mut self,
        state: &mut SymState,
        contract: &'a TContract,
        goal: Form,
        claim: Claim,
        span: Span,
        site: Site,
    ) -> Result<(), CompileError> {
        let gap = self.gap(state, contract, None, &claim, span, site)?;
        self.oblige_with(state, gap, goal, claim, span, site)
    }

    /// The goal, and what `gap` found in the same contract.
    pub(super) fn oblige_with(
        &mut self,
        state: &mut SymState,
        gap: Option<Gap>,
        goal: Form,
        claim: Claim,
        span: Span,
        site: Site,
    ) -> Result<(), CompileError> {
        let Some(Gap { missing }) = gap else { return self.oblige(state, goal, claim, span, site) };
        let (kind, text) = claim.title();
        let (kind, text) = (kind.to_string(), text.to_string());
        let count = self.report.obligations.len();
        self.oblige(state, goal, claim, span, site)?;
        self.checks.visit(site.0, site.1, false);
        self.report.obligations.truncate(count);
        self.record_as(&kind, &text, span, ObligationStatus::RuntimeChecked, None);
        if let Some(added) = self.report.obligations.get_mut(count) {
            added.missing = missing;
        }
        Ok(())
    }

    /// Verifies the operations of a contract like those of a statement, where
    /// `&&` and `||` skip their right side. Returns the first one that may fail
    /// at run time.
    pub(super) fn gap(
        &mut self,
        state: &SymState,
        contract: &'a TContract,
        callee: Option<&'a TFuncRef>,
        claim: &Claim,
        span: Span,
        site: Site,
    ) -> Result<Option<Gap>, CompileError> {
        if !self.is_recording() {
            return Ok(None);
        }
        let depth = self.inside.as_ref().map_or(0, |inside| inside.depth);
        if depth >= DEPTH {
            if self.mode == VerifyMode::Strict {
                let (message, hint) = claim.unproven();
                return Err(self.error(claim.code(), span, message).with_hint(hint));
            }
            return Ok(Some(Gap { missing: None }));
        }
        let (kind, text) = claim.title();
        let outer = self.inside.take();
        self.inside = Some(match &outer {
            // The outermost contract is the one that the program checks.
            Some(outer) => Inside { claim: outer.claim.clone(), callee, depth: depth + 1, ..*outer },
            None => {
                let site = match site.1 {
                    Check::Invariant(i) if kind == PRESERVED => (site.0, Check::Preserved(i)),
                    _ => site,
                };
                Inside { span, site, claim: format!("{kind} '{text}'"), callee, depth: 1 }
            }
        });
        // The contract stands in another function, so nothing here is about
        // the checks of this one.
        let checks = std::mem::replace(&mut self.checks, Checks::default());
        let was = std::mem::replace(&mut self.in_contract, false);
        let count = self.report.obligations.len();
        let result = self.eval(&contract.expr, &mut state.clone());
        self.in_contract = was;
        self.checks = checks;
        self.inside = outer;
        result?;
        let own = self.report.obligations.drain(count..);
        let open = own.into_iter().find(|o| o.status != ObligationStatus::Proven);
        Ok(open.map(|o| Gap { missing: Some(o.missing.unwrap_or(o.description)) }))
    }
}

impl<'a> FnVerifier<'a> {
    pub(super) fn slot_name(&self, slot: usize) -> &'a str {
        match self.inside.as_ref().and_then(|inside| inside.callee) {
            Some(callee) => callee.param_names.get(slot).map_or("result", String::as_str),
            None => &self.func.slot_names[slot],
        }
    }

    pub(super) fn slot_type(&self, slot: usize) -> &'a Type {
        match self.inside.as_ref().and_then(|inside| inside.callee) {
            Some(callee) => callee.param_types.get(slot).unwrap_or(&callee.return_type),
            None => &self.func.slot_types[slot],
        }
    }
}

/// An operation of a contract that was not proven.
pub(super) struct Gap {
    missing: Option<String>,
}
