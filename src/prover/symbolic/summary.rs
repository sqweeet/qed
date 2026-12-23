use std::collections::HashMap;

use crate::prover::linear::LinExpr;
use crate::prover::report::VerificationReport;
use crate::prover::VerifyMode;
use crate::sema::ir::{StructLayout, TFuncRef, TFunction};
use crate::syntax::ast::Type;

use super::{symval_structurally_eq, FnVerifier, SymState, SymVal};

const FIELD_VAR_STRIDE: usize = 1_000_000;
const PARAM_VAR_BASE: usize = 100_000_000;

pub(super) fn field_var(param_idx: usize, offset: usize) -> usize {
    1 + param_idx * FIELD_VAR_STRIDE + offset
}

pub(super) fn param_var(param_idx: usize) -> usize {
    PARAM_VAR_BASE + param_idx
}

/// Verified symbolic effect summary for a QED function.
/// Parameter field effects are affine expressions over initial receiver fields
/// and scalar parameters, encoded with synthetic variable IDs.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub(crate) struct FnSymSummary {
    /// `param_index -> field_offset -> Some(new_value)` (`None` = unknown)
    pub param_fields: HashMap<usize, HashMap<usize, Option<LinExpr>>>,
    /// For functions returning a pointer to a struct: known fields of the
    /// returned object. `None` when the return type is not a struct pointer.
    pub return_fields: Option<HashMap<usize, LinExpr>>,
    /// True if any parameter object's field may be written by the callee.
    pub changes_fields: bool,
}

pub(super) fn compute_summaries(
    program: &crate::sema::ir::CheckedProgram,
    registry: &HashMap<String, TFuncRef>,
    layouts: &HashMap<String, StructLayout>,
) -> HashMap<String, FnSymSummary> {
    let mut current: HashMap<String, FnSymSummary> = HashMap::new();
    for _ in 0..5 {
        let mut next: HashMap<String, FnSymSummary> = HashMap::new();
        for func in &program.functions {
            if !has_struct_interest(func) {
                continue;
            }
            let mut clone = func.clone();
            if let Some(summary) = extract_summary(&mut clone, registry, layouts, &current) {
                next.insert(func.key.clone(), summary);
            }
        }
        if next == current {
            break;
        }
        current = next;
    }
    current
}

fn has_struct_interest(func: &TFunction) -> bool {
    let struct_ptr = |ty: &Type| {
        matches!(ty, Type::Pointer(inner) if matches!(inner.as_ref(), Type::Struct(_, _)))
    };
    struct_ptr(&func.return_type)
        || func
            .params
            .iter()
            .any(|(_, _, ty)| struct_ptr(ty))
}

fn extract_summary(
    func: &mut TFunction,
    registry: &HashMap<String, TFuncRef>,
    layouts: &HashMap<String, StructLayout>,
    known: &HashMap<String, FnSymSummary>,
) -> Option<FnSymSummary> {
    let mut report = VerificationReport::new();
    let mut verifier = FnVerifier {
        fn_name: func.name.clone(),
        file: func.file.clone(),
        source: func.source.clone(),
        slot_names: func.slot_names.clone(),
        slot_types: func.slot_types.clone(),
        ensures: func.ensures.clone(),
        result_slot: func.result_slot,
        registry,
        layouts,
        summaries: known,
        mode: VerifyMode::Hybrid,
        report: &mut report,
        next_sym: 0,
        sym_names: HashMap::new(),
        loop_stack: Vec::new(),
        summary_mode: true,
        summary_exits: Vec::new(),
    };

    let mut state = SymState::new();
    for (pname, slot, pty) in &func.params {
        let val = verifier.fresh_sym_for_type(pname.clone(), pty, &mut state);
        state.env.insert(*slot, val);
    }

    // Map entry symbols to effect variables.
    let mut translate: HashMap<usize, usize> = HashMap::new();
    let mut param_objs: Vec<Option<usize>> = vec![None; func.params.len()];
    let mut param_fields: HashMap<usize, HashMap<usize, Option<LinExpr>>> = HashMap::new();
    for (idx, (_, slot, pty)) in func.params.iter().enumerate() {
        match state.env.get(slot) {
            Some(SymVal::Obj(obj)) => {
                param_objs[idx] = Some(*obj);
                if let Some(key) = FnVerifier::struct_layout_key(match pty {
                    Type::Pointer(inner) => inner.as_ref(),
                    other => other,
                }) {
                    if let Some(layout) = layouts.get(&key) {
                        let mut effects = HashMap::new();
                        for (_, _, off) in &layout.fields {
                            effects.insert(*off, None);
                            if let Some(SymVal::Lin(l)) = state.fields.get(&(*obj, *off)) {
                                if let Some(var) = single_var(l) {
                                    translate.insert(var, field_var(idx, *off));
                                }
                            }
                        }
                        param_fields.insert(idx, effects);
                    }
                }
            }
            Some(SymVal::Lin(l)) => {
                if let Some(var) = single_var(l) {
                    translate.insert(var, param_var(idx));
                }
            }
            _ => {}
        }
    }

    for req in &func.requires {
        let form = verifier.eval_bool_pure(&req.expr, &state);
        state.assume(form);
    }
    let initial_fields = state.fields.clone();

    if verifier.verify_stmts(&mut func.body, &mut state).is_err() {
        return None;
    }

    let mut exits = verifier.summary_exits.clone();
    if !state.terminated {
        exits.push((state, None));
    }
    if exits.is_empty() {
        return None;
    }
    let changes_fields = param_objs.iter().flatten().any(|obj| {
        initial_fields
            .iter()
            .filter(|((o, _), _)| o == obj)
            .any(|((o, off), init)| {
                exits.iter().any(|(ex, _)| match ex.fields.get(&(*o, *off)) {
                    Some(v) => !symval_structurally_eq(v, init),
                    None => true,
                })
            })
    });

    // Compute parameter field effects.
    for (idx, obj_opt) in param_objs.iter().enumerate() {
        let Some(obj) = *obj_opt else {
            continue;
        };
        let Some(layout) = layouts.get(
            &FnVerifier::struct_layout_key(match &func.params[idx].2 {
                Type::Pointer(inner) => inner.as_ref(),
                other => other,
            })
            .unwrap_or_default(),
        ) else {
            continue;
        };
        let entry = param_fields.entry(idx).or_default();
        for (_, _, off) in &layout.fields {
            let mut common: Option<LinExpr> = None;
            let mut ok = true;
            for (ex, _) in &exits {
                let Some(val) = ex.fields.get(&(obj, *off)) else {
                    ok = false;
                    break;
                };
                let Some(tr) = translate_lin(val, &translate) else {
                    ok = false;
                    break;
                };
                match &common {
                    None => common = Some(tr),
                    Some(prev) if *prev == tr => {}
                    Some(_) => {
                        ok = false;
                        break;
                    }
                }
            }
            entry.insert(*off, if ok { common } else { None });
        }
    }

    // Compute fields of a returned struct pointer (constructors / factories).
    let return_fields = match &func.return_type {
        Type::Pointer(inner) if matches!(inner.as_ref(), Type::Struct(_, _)) => {
            let key = FnVerifier::struct_layout_key(inner).unwrap_or_default();
            let mut out = HashMap::new();
            if let Some(layout) = layouts.get(&key) {
                for (_, _, off) in &layout.fields {
                    let mut common: Option<LinExpr> = None;
                    let mut ok = true;
                    for (ex, ret_sv) in &exits {
                        let Some(SymVal::Obj(obj)) = ret_sv else {
                            ok = false;
                            break;
                        };
                        let Some(val) = ex.fields.get(&(*obj, *off)) else {
                            ok = false;
                            break;
                        };
                        let Some(tr) = translate_lin(val, &translate) else {
                            ok = false;
                            break;
                        };
                        match &common {
                            None => common = Some(tr),
                            Some(prev) if *prev == tr => {}
                            Some(_) => {
                                ok = false;
                                break;
                            }
                        }
                    }
                    if ok {
                        if let Some(expr) = common {
                            out.insert(*off, expr);
                        }
                    }
                }
            }
            Some(out)
        }
        _ => None,
    };

    Some(FnSymSummary {
        param_fields,
        return_fields,
        changes_fields,
    })
}

fn single_var(l: &LinExpr) -> Option<usize> {
    if l.constant != 0 || l.terms.len() != 1 {
        return None;
    }
    let (&v, &c) = l.terms.iter().next()?;
    (c == 1).then_some(v)
}

fn translate_lin(val: &SymVal, translate: &HashMap<usize, usize>) -> Option<LinExpr> {
    let SymVal::Lin(l) = val else {
        return None;
    };
    let mut out = LinExpr::constant(l.constant);
    for (&v, &c) in &l.terms {
        let mapped = *translate.get(&v)?;
        let term = LinExpr::var(mapped).scale(c)?;
        out = out.add(&term)?;
    }
    Some(out)
}

pub(super) fn substitute_effect(
    expr: &LinExpr,
    state: &SymState,
    arg_vals: &[SymVal],
) -> Option<LinExpr> {
    let mut out = LinExpr::constant(expr.constant);
    for (&v, &c) in &expr.terms {
        let rep = if v >= PARAM_VAR_BASE {
            let pidx = v - PARAM_VAR_BASE;
            match arg_vals.get(pidx) {
                Some(SymVal::Lin(l)) => l.clone(),
                _ => return None,
            }
        } else if v >= 1 {
            let pidx = (v - 1) / FIELD_VAR_STRIDE;
            let off = (v - 1) % FIELD_VAR_STRIDE;
            let obj = match arg_vals.get(pidx) {
                Some(SymVal::Obj(o)) => *o,
                _ => return None,
            };
            match state.fields.get(&(obj, off)) {
                Some(SymVal::Lin(l)) => l.clone(),
                _ => return None,
            }
        } else {
            return None;
        };
        let scaled = rep.scale(c)?;
        out = out.add(&scaled)?;
    }
    Some(out)
}

pub(super) fn apply_call_effects(
    summary: &FnSymSummary,
    state: &mut SymState,
    arg_vals: &[SymVal],
) {
    for idx in 0..arg_vals.len() {
        let Some(SymVal::Obj(obj)) = arg_vals.get(idx) else {
            continue;
        };
        let Some(effects) = summary.param_fields.get(&idx) else {
            // No known effect info for this object parameter: invalidate its fields.
            let obj = *obj;
            state.fields.retain(|(o, _), _| *o != obj);
            continue;
        };
        let obj = *obj;
        let mut updates: Vec<(usize, Option<LinExpr>)> = Vec::new();
        for (&off, eff) in effects {
            let new_val = eff
                .as_ref()
                .and_then(|expr| substitute_effect(expr, state, arg_vals));
            updates.push((off, new_val));
        }
        for (off, new_val) in updates {
            match new_val {
                Some(l) => {
                    state.fields.insert((obj, off), SymVal::Lin(l));
                }
                None => {
                    state.fields.remove(&(obj, off));
                }
            }
        }
    }
}

pub(super) fn initialize_return_fields(
    summary: &FnSymSummary,
    state: &mut SymState,
    arg_vals: &[SymVal],
    ret_obj: usize,
) {
    if let Some(fields) = &summary.return_fields {
        for (&off, expr) in fields {
            if let Some(l) = substitute_effect(expr, state, arg_vals) {
                state.fields.insert((ret_obj, off), SymVal::Lin(l));
            }
        }
    }
}
