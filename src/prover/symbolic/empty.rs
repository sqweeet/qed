//! Values that may be empty because nothing was stored in them, see
//! `prover/empty.rs`: what a use of one has to prove, and where they come from.
use crate::diagnostics::{CompileError, Span};
use crate::prover::checks::Check;
use crate::prover::linear::Form;
use crate::sema::ir::{TExpr, TExprKind};
use crate::sema::names::is_written;
use crate::syntax::ast::Type;

use super::claim::Claim;
use super::{FnVerifier, SymState, SymVal};

impl Claim<'_> {
    /// The place that makes the value empty, for the hint of an error.
    pub(super) fn origin(&self) -> Option<String> {
        let Claim::Filled { source, .. } = self else { return None };
        Some(match &source.at {
            Some((file, _, span)) => format!("{} ({file}:{})", source.text, span.line),
            None => source.text.clone(),
        })
    }
}

impl<'a> FnVerifier<'a> {
    /// The function value of a call. Afterwards a variable is known to hold one.
    pub(super) fn check_filled(
        &mut self,
        callee: &'a TExpr,
        value: &SymVal,
        span: Span,
        state: &mut SymState,
    ) -> Result<(), CompileError> {
        let Some(source) = self.world.empty.source(&callee.ty).filter(|_| !self.in_contract) else { return Ok(()) };
        let goal = match value {
            SymVal::NonNull | SymVal::Raw { .. } => Form::True,
            _ => Form::Opaque,
        };
        self.oblige(state, goal, Claim::Filled { ty: &callee.ty, source }, span, (span, Check::Filled))?;
        if let TExprKind::LoadLocal(slot) = callee.kind {
            state.env.insert(slot, SymVal::NonNull);
        }
        Ok(())
    }

    /// The claim of a `match` that the compiler wrote: a method of an interface,
    /// a comparison or a copy. A `match` in the program is about its arms.
    pub(super) fn empty_match(&self, ty: &'a Type, span: Span) -> Option<Claim<'a>> {
        let source = self.world.empty.source(ty)?;
        self.is_made(span).then_some(Claim::Filled { ty, source })
    }

    /// No statement of a program has the place of its whole function.
    fn is_made(&self, span: Span) -> bool {
        is_written(&self.func.name) || span == self.func.span
    }

    /// An error in code that the compiler wrote shows where the value comes from.
    pub(super) fn error_of(&self, claim: &Claim, span: Span, message: String) -> CompileError {
        match claim {
            Claim::Filled { source, .. } if self.is_made(span) => match &source.at {
                Some((file, text, at)) => CompileError::with_span(claim.code(), file, text, *at, message),
                None => self.error(claim.code(), span, message),
            },
            _ => self.error(claim.code(), span, message),
        }
    }
}
