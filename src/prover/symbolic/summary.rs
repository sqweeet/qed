use std::collections::{HashMap, HashSet};

use crate::prover::linear::LinExpr;
use crate::prover::report::VerificationReport;
use crate::prover::VerifyMode;
use crate::sema::ir::{StructLayout, TFuncRef, TFunction};
use crate::syntax::ast::Type;

use super::{collect_entry_objs, symval_structurally_eq, FnVerifier, SymState, SymVal};

const FIELD_VAR_STRIDE: usize = 1_000_000;
const PARAM_VAR_BASE: usize = 100_000_000;
const MAX_ALIAS_PARAMS: usize = 5;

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
    /// Indices of parameters whose type is `*Struct`.
    pub struct_params: Vec<usize>,
    /// One summary per possible equality partition of the struct-pointer
    /// parameters. Distinct parameter objects are not assumed unique.
    pub scenarios: Vec<CallScenario>,
    /// True if any parameter object's field may be written by the callee.
    pub changes_fields: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct CallScenario {
    /// Canonical equality partition over `struct_params` (restricted growth).
    pub partition: Vec<usize>,
    /// `param_index -> field_offset -> Some(new_value)` (`None` = unknown)
    pub param_fields: HashMap<usize, HashMap<usize, Option<LinExpr>>>,
    /// For functions returning a fresh struct pointer: known fields.
    pub return_fields: Option<HashMap<usize, LinExpr>>,
    /// If the returned pointer is one of the input parameter objects.
    pub return_param: Option<usize>,
}

pub(super) fn compute_summaries(
    program: &crate::sema::ir::CheckedProgram,
    registry: &HashMap<String, TFuncRef>,
    layouts: &HashMap<String, StructLayout>,
) -> HashMap<String, FnSymSummary> {
    let max_iters = (program.functions.len().saturating_mul(2).max(16)).min(256);
    let mut current: HashMap<String, FnSymSummary> = HashMap::new();
    for _ in 0..max_iters {
        let mut next: HashMap<String, FnSymSummary> = HashMap::new();
        for func in &program.functions {
            if !has_struct_interest(func) {
                continue;
            }
            let struct_params: Vec<usize> = func
                .params
                .iter()
                .enumerate()
                .filter(|(_, (_, _, ty))| is_struct_ptr(ty))
                .map(|(idx, _)| idx)
                .collect();
            if struct_params.len() > MAX_ALIAS_PARAMS {
                next.insert(
                    func.key.clone(),
                    FnSymSummary {
                        struct_params,
                        scenarios: Vec::new(),
                        changes_fields: true,
                    },
                );
                continue;
            }
            let mut scenarios = Vec::new();
            let mut changes_fields = false;
            for partition in set_partitions(struct_params.len()) {
                let mut clone = func.clone();
                if let Some((scenario, changes)) = extract_scenario(
                    &mut clone,
                    registry,
                    layouts,
                    &current,
                    &partition,
                    &struct_params,
                ) {
                    scenarios.push(scenario);
                    changes_fields |= changes;
                }
            }
            scenarios.sort_by(|a, b| a.partition.cmp(&b.partition));
            next.insert(
                func.key.clone(),
                FnSymSummary {
                    struct_params,
                    scenarios,
                    changes_fields,
                },
            );
        }
        if next == current {
            break;
        }
        current = next;
    }
    current
}

fn is_struct_ptr(ty: &Type) -> bool {
    matches!(ty, Type::Pointer(inner) if matches!(inner.as_ref(), Type::Struct(_, _)))
}

fn has_struct_interest(func: &TFunction) -> bool {
    is_struct_ptr(&func.return_type)
        || func.params.iter().any(|(_, _, ty)| is_struct_ptr(ty))
}

/// Canonical set partitions (restricted growth strings).
fn set_partitions(k: usize) -> Vec<Vec<usize>> {
    if k == 0 {
        return vec![Vec::new()];
    }
    fn rec(i: usize, max_label: usize, cur: &mut Vec<usize>, out: &mut Vec<Vec<usize>>) {
        if i == cur.len() {
            out.push(cur.clone());
            return;
        }
        for label in 0..=max_label + 1 {
            cur[i] = label;
            rec(i + 1, max_label.max(label), cur, out);
        }
    }
    let mut cur = vec![0usize; k];
    let mut out = Vec::new();
    rec(1, 0, &mut cur, &mut out);
    out
}

fn extract_scenario(
    func: &mut TFunction,
    registry: &HashMap<String, TFuncRef>,
    layouts: &HashMap<String, StructLayout>,
    known: &HashMap<String, FnSymSummary>,
    partition: &[usize],
    struct_params: &[usize],
) -> Option<(CallScenario, bool)> {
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
    let mut block_objs: HashMap<usize, (usize, usize)> = HashMap::new();
    for (idx, (pname, slot, pty)) in func.params.iter().enumerate() {
        if let Some(pos) = struct_params.iter().position(|&p| p == idx) {
            let block = partition[pos];
            if let Some((obj, _)) = block_objs.get(&block).copied() {
                state.env.insert(*slot, SymVal::Obj(obj));
            } else {
                let val = verifier.fresh_sym_for_type(pname.clone(), pty, &mut state);
                if let SymVal::Obj(obj) = val {
                    block_objs.insert(block, (obj, idx));
                }
                state.env.insert(*slot, val);
            }
        } else {
            let val = verifier.fresh_sym_for_type(pname.clone(), pty, &mut state);
            state.env.insert(*slot, val);
        }
    }

    // Formal parameters in different partition blocks are assumed distinct for
    // this scenario; nested pointer fields remain possible aliases of any object.
    let top_objs: HashSet<usize> = block_objs.values().map(|(obj, _)| *obj).collect();
    let entry_objs = collect_entry_objs(&state);
    for i in 0..entry_objs.len() {
        for j in (i + 1)..entry_objs.len() {
            let (a, b) = (entry_objs[i], entry_objs[j]);
            if top_objs.contains(&a) && top_objs.contains(&b) {
                continue;
            }
            state.add_may_alias(a, b);
        }
    }

    let mut translate: HashMap<usize, usize> = HashMap::new();
    let mut param_objs: Vec<Option<usize>> = vec![None; func.params.len()];
    let mut rep_for_obj: HashMap<usize, usize> = HashMap::new();
    let mut param_fields: HashMap<usize, HashMap<usize, Option<LinExpr>>> = HashMap::new();
    for (idx, (_, slot, pty)) in func.params.iter().enumerate() {
        match state.env.get(slot) {
            Some(SymVal::Obj(obj)) => {
                param_objs[idx] = Some(*obj);
                if rep_for_obj.contains_key(obj) {
                    continue;
                }
                rep_for_obj.insert(*obj, idx);
                let inner = match pty {
                    Type::Pointer(inner) => inner.as_ref(),
                    other => other,
                };
                if let Some(layout) = FnVerifier::struct_layout_key(inner)
                    .and_then(|key| layouts.get(&key))
                {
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

    // Compute parameter field effects only for the representative of each
    // runtime object in this equality partition.
    for (idx, obj_opt) in param_objs.iter().enumerate() {
        let Some(obj) = *obj_opt else {
            continue;
        };
        if rep_for_obj.get(&obj).copied() != Some(idx) {
            continue;
        }
        let inner = match &func.params[idx].2 {
            Type::Pointer(inner) => inner.as_ref(),
            other => other,
        };
        let Some(layout) =
            FnVerifier::struct_layout_key(inner).and_then(|key| layouts.get(&key))
        else {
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

    let mut all_exit_param_same = true;
    let mut common_param: Option<usize> = None;
    let mut all_exit_fresh = true;
    for (ex, ret_sv) in &exits {
        match ret_sv {
            Some(SymVal::Obj(obj)) => {
                if let Some(pidx) = param_objs.iter().position(|o| *o == Some(*obj)) {
                    all_exit_fresh = false;
                    if let Some(prev) = common_param {
                        if param_objs[prev] != Some(*obj) {
                            all_exit_param_same = false;
                        }
                    } else {
                        common_param = Some(pidx);
                    }
                } else {
                    all_exit_param_same = false;
                    if !ex.fresh_objs.contains(obj) {
                        all_exit_fresh = false;
                    }
                }
            }
            _ => {
                all_exit_param_same = false;
                all_exit_fresh = false;
            }
        }
    }

    let return_param = if all_exit_param_same { common_param } else { None };
    let return_fields = if all_exit_param_same {
        None
    } else if all_exit_fresh && matches!(func.return_type, Type::Pointer(ref inner) if matches!(inner.as_ref(), Type::Struct(_, _))) {
        let Type::Pointer(inner) = &func.return_type else {
            unreachable!();
        };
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
    } else {
        None
    };

    Some((
        CallScenario {
            partition: partition.to_vec(),
            param_fields,
            return_fields,
            return_param,
        },
        changes_fields,
    ))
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

pub(super) fn select_scenario<'a>(
    summary: &'a FnSymSummary,
    state: &SymState,
    arg_vals: &[SymVal],
) -> Option<&'a CallScenario> {
    let mut objs = Vec::with_capacity(summary.struct_params.len());
    for &pidx in &summary.struct_params {
        match arg_vals.get(pidx) {
            Some(SymVal::Obj(obj)) => objs.push(*obj),
            _ => return None,
        }
    }
    let mut labels: Vec<usize> = Vec::with_capacity(objs.len());
    for i in 0..objs.len() {
        if let Some(j) = (0..i).find(|&j| objs[j] == objs[i]) {
            labels.push(labels[j]);
        } else {
            if (0..i).any(|j| state.may_alias(objs[i], objs[j])) {
                // The caller itself only knows a possible alias; do not pick a
                // must-same or must-distinct callee summary.
                return None;
            }
            let next = labels.iter().copied().max().map(|m| m + 1).unwrap_or(0);
            labels.push(next);
        }
    }
    summary.scenarios.iter().find(|s| s.partition == labels)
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

/// Apply a selected callee scenario to the caller state. All final effects are
/// substituted against the pre-call snapshot, then every field of possible
/// alias objects becomes unknown before the callee's final values are stored.
pub(super) fn apply_call_effects(
    scenario: &CallScenario,
    struct_params: &[usize],
    state: &mut SymState,
    arg_vals: &[SymVal],
) {
    let snapshot = state.clone();
    let mut block_reps: Vec<usize> = Vec::new();
    for (pos, &pidx) in struct_params.iter().enumerate() {
        let block = scenario.partition.get(pos).copied().unwrap_or(pos);
        if !scenario
            .partition
            .iter()
            .enumerate()
            .take(pos)
            .any(|(_, b)| *b == block)
        {
            block_reps.push(pidx);
        }
    }

    let mut effects_for_block: Vec<(usize, Vec<(usize, SymVal)>)> = Vec::new();
    for pidx in block_reps {
        let Some(SymVal::Obj(obj)) = arg_vals.get(pidx) else {
            continue;
        };
        let mut updates = Vec::new();
        if let Some(effects) = scenario.param_fields.get(&pidx) {
            for (&off, eff) in effects {
                let new_val = eff
                    .as_ref()
                    .and_then(|expr| substitute_effect(expr, &snapshot, arg_vals))
                    .map(SymVal::Lin)
                    .unwrap_or(SymVal::Opaque);
                updates.push((off, new_val));
            }
        }
        effects_for_block.push((*obj, updates));
    }

    for (obj, updates) in effects_for_block {
        let group = state.alias_group(obj);
        let keys: Vec<(usize, usize)> = state
            .fields
            .keys()
            .filter(|(o, _)| group.contains(o))
            .copied()
            .collect();
        for key in keys {
            state.fields.insert(key, SymVal::Opaque);
        }
        for &alias in &group {
            if alias == obj {
                continue;
            }
            for (off, _) in &updates {
                state.fields.insert((alias, *off), SymVal::Opaque);
            }
        }
        for (off, val) in updates {
            state.fields.insert((obj, off), val);
        }
    }
}

pub(super) fn invalidate_call_args(state: &mut SymState, arg_vals: &[SymVal]) {
    for av in arg_vals {
        if let SymVal::Obj(obj) = av {
            state.invalidate_alias_group_fields(*obj);
        }
    }
}

pub(super) fn initialize_return_fields(
    return_fields: &HashMap<usize, LinExpr>,
    state: &mut SymState,
    snapshot: &SymState,
    arg_vals: &[SymVal],
    ret_obj: usize,
) {
    for (&off, expr) in return_fields {
        if let Some(l) = substitute_effect(expr, snapshot, arg_vals) {
            state.fields.insert((ret_obj, off), SymVal::Lin(l));
        }
    }
}
