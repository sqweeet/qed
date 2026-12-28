//! Calls: the preconditions they have to prove, what they may write, and what
//! is known about their result.
use crate::diagnostics::{CompileError, Span};
use crate::prover::checks::Check;
use crate::prover::effects::Effects;
use crate::prover::hash::HashMap;
use crate::prover::linear::Form;
use crate::prover::solver::Origin;
use crate::sema::ir::{TContract, TExpr};
use crate::syntax::ast::Type;

use super::obligation::Claim;
use super::{FnVerifier, SymState, SymVal};

impl<'a> FnVerifier<'a> {
    pub(super) fn call(
        &mut self,
        key: &'a str,
        args: &'a [TExpr],
        ret_ty: &Type,
        span: Span,
        state: &mut SymState,
    ) -> Result<SymVal, CompileError> {
        let effects = self.world.call_effects(key);
        let callee = self.world.registry.get(key);
        let (Some(callee), false) = (callee, self.in_contract) else {
            return self.call_blind(args, ret_ty, effects, state);
        };
        let vals = self.arguments(args, state)?;
        let mut env: HashMap<usize, SymVal> = vals.iter().cloned().enumerate().collect();

        let kind = format!("call requires {}", callee.display_name);
        for (i, goal) in self.contracts_of(&callee.requires, &mut env, state).into_iter().enumerate() {
            let claim = Claim::Contract { code: "E0402", kind: &kind, text: &callee.requires[i].raw_text };
            self.oblige(state, goal, claim, span, (span, Check::Requires(i)))?;
        }

        self.read_summaries.insert(key);
        let summary = self.summaries.get(key);
        let scenario = summary.and_then(|s| self.select_scenario(s, state, &vals));
        let result = match scenario {
            Some(scenario) => self.apply_scenario(scenario, state, &vals, args, ret_ty, effects),
            None => {
                self.call_effects(state, &vals, args, effects);
                None
            }
        };
        let result = result.unwrap_or_else(|| {
            // The contract of the callee is all a caller may rely on.
            self.havoc_value(&format!("__ret_{}", callee.display_name), ret_ty)
        });

        if let Some(slot) = callee.result_slot {
            env.insert(slot, result.clone());
        }
        for form in self.contracts_of(&callee.ensures, &mut env, state) {
            state.assume(form);
        }
        Ok(result)
    }

    /// The contracts of a callee, over its own parameter slots.
    fn contracts_of(
        &mut self,
        contracts: &'a [TContract],
        env: &mut HashMap<usize, SymVal>,
        state: &mut SymState,
    ) -> Vec<Form> {
        std::mem::swap(env, &mut state.env);
        let forms = contracts.iter().map(|c| self.contract(c, state)).collect();
        std::mem::swap(env, &mut state.env);
        forms
    }

    fn arguments(&mut self, args: &'a [TExpr], state: &mut SymState) -> Result<Vec<SymVal>, CompileError> {
        let mut vals = Vec::with_capacity(args.len());
        for arg in args {
            vals.push(self.eval(arg, state)?);
        }
        // The callee copies a struct passed by value when it starts, so a later
        // argument can still change it.
        for (val, arg) in vals.iter_mut().zip(args) {
            if let Some(id) = self.world.struct_id(&arg.ty) {
                *val = SymVal::Obj(self.copy_struct(state, val, id));
            }
        }
        Ok(vals)
    }

    /// A call whose target or meaning is not known here.
    pub(super) fn call_blind(
        &mut self,
        args: &'a [TExpr],
        ret_ty: &Type,
        effects: &Effects,
        state: &mut SymState,
    ) -> Result<SymVal, CompileError> {
        let vals = self.arguments(args, state)?;
        self.call_effects(state, &vals, args, effects);
        Ok(self.fresh("__ret".into(), ret_ty, Origin::Lost))
    }

    pub(super) fn call_effects(&mut self, state: &mut SymState, vals: &[SymVal], args: &[TExpr], effects: &Effects) {
        if !effects.is_empty() {
            let typed: Vec<(SymVal, Type)> =
                vals.iter().cloned().zip(args.iter().map(|a| a.ty.clone())).collect();
            let reach = (!effects.foreign).then(|| self.reach(state, &typed));
            self.forget(state, effects, reach.as_ref());
        }
        // The callee may keep or return any of them.
        vals.iter().for_each(|val| self.expose(state, val));
    }
}
