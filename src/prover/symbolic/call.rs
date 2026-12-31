//! Calls: the preconditions they have to prove, what they may write, and what
//! is known about their result.
use crate::diagnostics::{CompileError, Span};
use crate::prover::checks::Check;
use crate::prover::effects::Effects;
use crate::prover::hash::HashMap;
use crate::prover::linear::Form;
use crate::prover::prepare::is_replaced;
use crate::prover::solver::Origin;
use crate::sema::closures::is_closure_call;
use crate::sema::ir::{TContract, TExpr};
use crate::syntax::ast::Type;

use super::obligation::Claim;
use super::{FnVerifier, SymState, SymVal};

impl<'a> FnVerifier<'a> {
    pub(super) fn call(
        &mut self,
        (key, by_index): (&'a str, bool),
        args: &'a [TExpr],
        ret_ty: &Type,
        span: Span,
        state: &mut SymState,
    ) -> Result<SymVal, CompileError> {
        let effects = self.world.call_effects(key);
        let callee = self.world.registry.get(key);
        let types = callee.map(|c| c.param_types.as_slice());
        let (Some(callee), false) = (callee, self.in_contract) else {
            return self.call_blind(args, types, ret_ty, effects, state);
        };
        let vals = self.arguments(args, types, state)?;
        let mut env: HashMap<usize, SymVal> = vals.iter().cloned().enumerate().collect();

        let kind = format!("call requires {}", callee.display_name);
        for (i, goal) in self.contracts_of(&callee.requires, &mut env, state).into_iter().enumerate() {
            let contract = &callee.requires[i];
            let text = &contract.raw_text;
            let claim = match by_index {
                true => Claim::Element { kind: &kind, text },
                false => Claim::Contract { code: "E0402", kind: &kind, text },
            };
            let site = (span, Check::Requires(i));
            std::mem::swap(&mut env, &mut state.env);
            let gap = self.gap(state, contract, Some(callee), &claim, span, site);
            std::mem::swap(&mut env, &mut state.env);
            self.oblige_with(state, gap?, goal, claim, span, site)?;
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
            // The contract of the callee is all a caller may rely on. A closure
            // has no way to state one.
            let origin = if is_closure_call(key) { Origin::Lost } else { Origin::Result };
            self.havoc_value(&format!("__qed_ret_{}", callee.display_name), ret_ty, origin)
        });

        if let Some(slot) = callee.result_slot {
            env.insert(slot, result.clone());
        }
        for form in self.contracts_of(&callee.ensures, &mut env, state) {
            state.assume(form);
        }
        state.skipped = true;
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

    /// The receiver of `value.method()` is an inline struct for a parameter that
    /// is a pointer: the callee works on the struct itself, not on a copy.
    fn arguments(
        &mut self,
        args: &'a [TExpr],
        params: Option<&[Type]>,
        state: &mut SymState,
    ) -> Result<Vec<SymVal>, CompileError> {
        let mut vals = Vec::with_capacity(args.len());
        let mut copies = Vec::new();
        for (i, arg) in args.iter().enumerate() {
            let mut val = self.eval(arg, state)?;
            let param = params.and_then(|params| params.get(i)).unwrap_or(&arg.ty);
            if let Some(id) = self.world.struct_id(param) {
                let copy = self.copy_struct(state, &val, id);
                if let SymVal::Obj(source) = val {
                    copies.push((copy, source));
                }
                val = SymVal::Obj(copy);
            } else if matches!(arg.ty, Type::Slice(_) | Type::Str)
                && is_replaced(self.world, arg, &args[i + 1..])
            {
                val = self.fresh("__qed_arg".into(), &arg.ty, Origin::Lost);
            }
            vals.push(val);
        }
        copies.into_iter().for_each(|(copy, source)| self.blur(state, copy, source));
        Ok(vals)
    }

    /// A struct passed by value is saved when it is evaluated if the call keeps
    /// a runtime check, otherwise the callee copies it when it starts. What a
    /// later argument changed in between is unknown.
    fn blur(&mut self, state: &mut SymState, copy: usize, source: usize) {
        for (_, ty, offset) in self.world.structs[self.objects[copy].ty].fields.clone() {
            let early = self.load_field(state, copy, offset, &ty);
            let late = self.load_field(state, source, offset, &ty);
            match (&early, &late) {
                (SymVal::Obj(copy), SymVal::Obj(source)) if self.world.struct_id(&ty).is_some() => {
                    self.blur(state, *copy, *source)
                }
                _ if early.same(&late) => {}
                _ => {
                    let lost = self.fresh("__qed_arg".into(), &ty, Origin::Lost);
                    state.fields.insert((copy, offset), lost);
                }
            }
        }
    }

    /// A call whose target or meaning is not known here.
    pub(super) fn call_blind(
        &mut self,
        args: &'a [TExpr],
        params: Option<&[Type]>,
        ret_ty: &Type,
        effects: &Effects,
        state: &mut SymState,
    ) -> Result<SymVal, CompileError> {
        let vals = self.arguments(args, params, state)?;
        self.call_effects(state, &vals, args, effects);
        Ok(self.fresh("__qed_ret".into(), ret_ty, Origin::Lost))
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
        state.skipped = true;
    }
}
