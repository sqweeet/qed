use std::collections::HashMap as Table;

use crate::prover::hash::{HashMap, HashSet};

use crate::prover::linear::LinExpr;
use crate::prover::report::VerificationReport;
use crate::prover::solver::Solver;
use crate::prover::VerifyMode;
use crate::sema::ir::{StructLayout, TFuncRef, TFunction};
use crate::syntax::ast::Type;

use super::{collect_entry_objs, symval_structurally_eq, FnVerifier, SymState, SymVal};

const MAX_ALIAS_PARAMS: usize = 5;

/// Where a synthetic variable in a summary expression comes from at the
/// caller. Paths are field-offset chains from a parameter object to a nested
/// pointer object (empty path = the parameter object itself).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum EffectInput {
    Scalar(usize),
    Field {
        param_idx: usize,
        path: Vec<usize>,
        offset: usize,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum FieldEffect {
    Keep,
    Set(LinExpr),
    Unknown,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub(super) struct ObjectEffects {
    pub fields: HashMap<usize, FieldEffect>,
}

/// Verified symbolic effect summary for a QED function.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub(crate) struct FnSymSummary {
    /// Indices of parameters whose type is `*Struct`.
    pub struct_params: Vec<usize>,
    /// One summary per possible equality partition of the struct-pointer
    /// parameters. Distinct parameter objects are not assumed unique.
    pub scenarios: Vec<CallScenario>,
    /// True if any parameter object or reachable nested object field may be
    /// written by the callee.
    pub changes_fields: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct CallScenario {
    /// Canonical equality partition over `struct_params` (restricted growth).
    pub(super) partition: Vec<usize>,
    /// Mapping for all synthetic effect-input variable IDs used in this scenario.
    pub(super) inputs: HashMap<usize, EffectInput>,
    /// Representative param index -> field-path -> changed field effects.
    /// Paths with only unchanged (`Keep`) fields are omitted.
    pub(super) objects: HashMap<usize, HashMap<Vec<usize>, ObjectEffects>>,
    /// For functions returning a fresh struct pointer: known fields.
    pub(super) return_fields: Option<HashMap<usize, LinExpr>>,
    /// If the returned pointer is one of the input parameter objects.
    pub(super) return_param: Option<usize>,
    /// Unknown/loop/deep mutation: invalidate every reachable object graph.
    pub(super) invalidate_reachable: bool,
}

pub(super) fn compute_summaries(
    program: &crate::sema::ir::CheckedProgram,
    registry: &Table<String, TFuncRef>,
    layouts: &Table<String, StructLayout>,
    solver: &mut Solver,
) -> HashMap<String, FnSymSummary> {
    let max_iters = (program.functions.len().saturating_mul(2).max(16)).min(256);
    let mut current: HashMap<String, FnSymSummary> = HashMap::default();
    // Summaries each function read last time. A function is analysed again only
    // when one of them changed, so the result equals a full recomputation.
    let mut reads: HashMap<String, HashSet<String>> = HashMap::default();
    let mut changed: HashSet<String> = HashSet::default();
    for _ in 0..max_iters {
        let mut next: HashMap<String, FnSymSummary> = HashMap::default();
        for func in &program.functions {
            if !has_struct_interest(func) {
                continue;
            }
            if let (Some(old), Some(read)) = (current.get(&func.key), reads.get(&func.key)) {
                if read.is_disjoint(&changed) {
                    next.insert(func.key.clone(), old.clone());
                    continue;
                }
            }
            let mut read = HashSet::default();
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
                    solver,
                    &mut read,
                ) {
                    scenarios.push(scenario);
                    changes_fields |= changes;
                }
            }
            reads.insert(func.key.clone(), read);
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
        changed = next
            .iter()
            .filter(|(key, summary)| current.get(*key) != Some(*summary))
            .map(|(key, _)| key.clone())
            .collect();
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

/// Collects all objects reachable from `root` through concrete `Obj` pointer
/// fields, assigning each object one deterministic shortest path. Cycles and
/// shared descendants are handled by the visited set.
fn collect_paths(
    fields: &HashMap<(usize, usize), SymVal>,
    root: usize,
) -> Vec<(Vec<usize>, usize)> {
    fn dfs(
        obj: usize,
        path: &[usize],
        fields: &HashMap<(usize, usize), SymVal>,
        visited: &mut HashSet<usize>,
        out: &mut Vec<(Vec<usize>, usize)>,
    ) {
        if !visited.insert(obj) {
            return;
        }
        out.push((path.to_vec(), obj));
        let mut offsets: Vec<usize> = fields
            .iter()
            .filter_map(|((o, off), val)| {
                if *o == obj && matches!(val, SymVal::Obj(_)) {
                    Some(*off)
                } else {
                    None
                }
            })
            .collect();
        offsets.sort_unstable();
        for off in offsets {
            if let Some(SymVal::Obj(child)) = fields.get(&(obj, off)) {
                let mut next = path.to_vec();
                next.push(off);
                dfs(*child, &next, fields, visited, out);
            }
        }
    }
    let mut out = Vec::new();
    let mut visited = HashSet::default();
    dfs(root, &[], fields, &mut visited, &mut out);
    out
}

fn extract_scenario(
    func: &mut TFunction,
    registry: &Table<String, TFuncRef>,
    layouts: &Table<String, StructLayout>,
    known: &HashMap<String, FnSymSummary>,
    partition: &[usize],
    struct_params: &[usize],
    solver: &mut Solver,
    read: &mut HashSet<String>,
) -> Option<(CallScenario, bool)> {
    solver.start_function();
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
        read_summaries: Default::default(),
        mode: VerifyMode::Hybrid,
        report: &mut report,
        solver,
        loop_stack: Vec::new(),
        summary_mode: true,
        summary_exits: Vec::new(),
    };

    let mut state = SymState::new();
    let mut block_objs: HashMap<usize, (usize, usize)> = HashMap::default();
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

    let mut param_objs: Vec<Option<usize>> = vec![None; func.params.len()];
    let mut rep_for_obj: HashMap<usize, usize> = HashMap::default();
    let mut roots: Vec<(usize, usize)> = Vec::new();
    for (idx, (_, slot, _)) in func.params.iter().enumerate() {
        if let Some(SymVal::Obj(obj)) = state.env.get(slot) {
            param_objs[idx] = Some(*obj);
            if !rep_for_obj.contains_key(obj) {
                rep_for_obj.insert(*obj, idx);
                roots.push((idx, *obj));
            }
        }
    }

    let mut root_paths: HashMap<usize, Vec<(Vec<usize>, usize)>> = HashMap::default();
    for &(pidx, obj) in &roots {
        root_paths.insert(pidx, collect_paths(&state.fields, obj));
    }

    let mut translate: HashMap<usize, usize> = HashMap::default();
    let mut inputs: HashMap<usize, EffectInput> = HashMap::default();
    let mut next_input = 1usize;
    let register_input = |var: usize,
                              src: EffectInput,
                              translate: &mut HashMap<usize, usize>,
                              inputs: &mut HashMap<usize, EffectInput>,
                              next_input: &mut usize| {
        if !translate.contains_key(&var) {
            let id = *next_input;
            *next_input += 1;
            translate.insert(var, id);
            inputs.insert(id, src);
        }
    };

    for (idx, (_, slot, _)) in func.params.iter().enumerate() {
        if let Some(SymVal::Lin(l)) = state.env.get(slot) {
            if let Some(var) = single_var(l) {
                register_input(
                    var,
                    EffectInput::Scalar(idx),
                    &mut translate,
                    &mut inputs,
                    &mut next_input,
                );
            }
        }
    }
    for &(pidx, _) in &roots {
        if let Some(paths) = root_paths.get(&pidx).cloned() {
            for (path, obj) in paths {
                let mut offs: Vec<usize> = state
                    .fields
                    .keys()
                    .filter_map(|(o, off)| if *o == obj { Some(*off) } else { None })
                    .collect();
                offs.sort_unstable();
                for off in offs {
                    if let Some(SymVal::Lin(l)) = state.fields.get(&(obj, off)) {
                        if let Some(var) = single_var(l) {
                            register_input(
                                var,
                                EffectInput::Field {
                                    param_idx: pidx,
                                    path: path.clone(),
                                    offset: off,
                                },
                                &mut translate,
                                &mut inputs,
                                &mut next_input,
                            );
                        }
                    }
                }
            }
        }
    }

    for req in &func.requires {
        let form = verifier.eval_bool_pure(&req.expr, &state);
        state.assume(form);
    }
    let initial_fields = state.fields.clone();

    let verified = verifier.verify_stmts(&mut func.body, &mut state);
    read.extend(verifier.read_summaries.take());
    if verified.is_err() {
        return None;
    }

    let mut exits = verifier.summary_exits.clone();
    if !state.terminated {
        exits.push((state, None));
    }
    if exits.is_empty() {
        return None;
    }

    let invalidate_reachable = exits.iter().any(|(ex, _)| ex.deep_mutation);
    let mut objects: HashMap<usize, HashMap<Vec<usize>, ObjectEffects>> = HashMap::default();
    let mut changes = invalidate_reachable;
    for &(pidx, _) in &roots {
        let paths = root_paths.get(&pidx).cloned().unwrap_or_default();
        for (path, obj) in paths {
            let mut offs: Vec<usize> = initial_fields
                .keys()
                .filter_map(|(o, off)| if *o == obj { Some(*off) } else { None })
                .collect();
            offs.sort_unstable();
            let mut obj_effects = ObjectEffects::default();
            for off in offs {
                let Some(init_val) = initial_fields.get(&(obj, off)) else {
                    continue;
                };
                let mut unchanged = true;
                for (ex, _) in &exits {
                    match ex.fields.get(&(obj, off)) {
                        Some(v) if symval_structurally_eq(v, init_val) => {}
                        _ => {
                            unchanged = false;
                            break;
                        }
                    }
                }
                let effect = if unchanged {
                    FieldEffect::Keep
                } else {
                    let mut common: Option<LinExpr> = None;
                    let mut ok = true;
                    for (ex, _) in &exits {
                        let Some(val) = ex.fields.get(&(obj, off)) else {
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
                        common.map(FieldEffect::Set).unwrap_or(FieldEffect::Unknown)
                    } else {
                        FieldEffect::Unknown
                    }
                };
                if effect != FieldEffect::Keep {
                    changes = true;
                    obj_effects.fields.insert(off, effect);
                }
            }
            if !obj_effects.fields.is_empty() {
                objects.entry(pidx).or_default().insert(path, obj_effects);
            }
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
    } else if all_exit_fresh
        && matches!(func.return_type, Type::Pointer(ref inner) if matches!(inner.as_ref(), Type::Struct(_, _)))
    {
        let Type::Pointer(inner) = &func.return_type else {
            unreachable!();
        };
        let key = FnVerifier::struct_layout_key(inner).unwrap_or_default();
        let mut out = HashMap::default();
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
            inputs,
            objects,
            return_fields,
            return_param,
            invalidate_reachable,
        },
        changes,
    ))
}

fn single_var(l: &LinExpr) -> Option<usize> {
    if l.constant != 0 || l.terms.len() != 1 {
        return None;
    }
    let &(v, c) = l.terms.first()?;
    (c == 1).then_some(v)
}

fn translate_lin(val: &SymVal, translate: &HashMap<usize, usize>) -> Option<LinExpr> {
    let SymVal::Lin(l) = val else {
        return None;
    };
    let mut out = LinExpr::constant(l.constant);
    for &(v, c) in &l.terms {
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

fn resolve_path(state: &SymState, root_obj: usize, path: &[usize]) -> Option<usize> {
    let mut obj = root_obj;
    for &off in path {
        match state.fields.get(&(obj, off)) {
            Some(SymVal::Obj(child)) => obj = *child,
            _ => return None,
        }
    }
    Some(obj)
}

fn substitute_effect(
    expr: &LinExpr,
    state: &SymState,
    inputs: &HashMap<usize, EffectInput>,
    arg_vals: &[SymVal],
) -> Option<LinExpr> {
    let mut out = LinExpr::constant(expr.constant);
    for &(v, c) in &expr.terms {
        let rep = match inputs.get(&v)? {
            EffectInput::Scalar(pidx) => match arg_vals.get(*pidx) {
                Some(SymVal::Lin(l)) => l.clone(),
                _ => return None,
            },
            EffectInput::Field {
                param_idx,
                path,
                offset,
            } => {
                let root_obj = match arg_vals.get(*param_idx) {
                    Some(SymVal::Obj(o)) => *o,
                    _ => return None,
                };
                let obj = resolve_path(state, root_obj, path)?;
                match state.fields.get(&(obj, *offset)) {
                    Some(SymVal::Lin(l)) => l.clone(),
                    _ => return None,
                }
            }
        };
        let scaled = rep.scale(c)?;
        out = out.add(&scaled)?;
    }
    Some(out)
}

/// Apply a selected callee scenario to the caller state. Effects are resolved
/// against a pre-call snapshot, including nested pointer paths. Only changed
/// fields are touched; aliases of changed objects become unknown.
pub(super) fn apply_call_effects(
    scenario: &CallScenario,
    struct_params: &[usize],
    state: &mut SymState,
    arg_vals: &[SymVal],
) {
    if scenario.invalidate_reachable {
        invalidate_call_args(state, arg_vals);
        return;
    }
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

    let mut pending: HashMap<(usize, usize), FieldEffect> = HashMap::default();
    for pidx in block_reps {
        let Some(SymVal::Obj(root_obj)) = arg_vals.get(pidx) else {
            continue;
        };
        let Some(path_map) = scenario.objects.get(&pidx) else {
            continue;
        };
        for (path, obj_effects) in path_map {
            let Some(target_obj) = resolve_path(&snapshot, *root_obj, path) else {
                // The changed nested object is not identifiable in the caller
                // (unknown pointer fact): conservatively drop all field facts.
                state.invalidate_all_fields();
                return;
            };
            for (&off, eff) in &obj_effects.fields {
                let resolved = match eff {
                    FieldEffect::Keep => continue,
                    FieldEffect::Unknown => FieldEffect::Unknown,
                    FieldEffect::Set(expr) => {
                        match substitute_effect(expr, &snapshot, &scenario.inputs, arg_vals) {
                            Some(l) => FieldEffect::Set(l),
                            None => FieldEffect::Unknown,
                        }
                    }
                };
                pending
                    .entry((target_obj, off))
                    .and_modify(|prev| {
                        *prev = match (&*prev, &resolved) {
                            (FieldEffect::Set(a), FieldEffect::Set(b)) if a == b => {
                                FieldEffect::Set(a.clone())
                            }
                            _ => FieldEffect::Unknown,
                        };
                    })
                    .or_insert(resolved);
            }
        }
    }
    if pending.is_empty() {
        return;
    }

    // If two abstract target objects are possible aliases and both receive a
    // field effect, merge them to Unknown before expanding alias groups.
    let keys: Vec<(usize, usize)> = pending.keys().copied().collect();
    let mut conflicts: Vec<(usize, usize)> = Vec::new();
    for &(obj, off) in &keys {
        for alias in state.alias_group(obj) {
            if alias == obj {
                continue;
            }
            if let Some(other) = pending.get(&(alias, off)) {
                if other != &pending[&(obj, off)] || !matches!(other, FieldEffect::Keep) {
                    if other != &pending[&(obj, off)] {
                        conflicts.push((obj, off));
                        conflicts.push((alias, off));
                    }
                }
            }
        }
    }
    for key in conflicts {
        pending.insert(key, FieldEffect::Unknown);
    }

    let mut to_set: HashMap<(usize, usize), SymVal> = HashMap::default();
    for (&(obj, off), eff) in &pending {
        let val = match eff {
            FieldEffect::Set(expr) => SymVal::Lin(expr.clone()),
            _ => SymVal::Opaque,
        };
        to_set.insert((obj, off), val);
        for alias in state.alias_group(obj) {
            if alias != obj {
                to_set.entry((alias, off)).or_insert(SymVal::Opaque);
            }
        }
    }
    for (pair, val) in to_set {
        state.fields.insert(pair, val);
    }
}

pub(super) fn invalidate_call_args(state: &mut SymState, arg_vals: &[SymVal]) {
    let mut visited: HashSet<usize> = HashSet::default();
    let mut work: Vec<usize> = arg_vals
        .iter()
        .filter_map(|av| match av {
            SymVal::Obj(o) => Some(*o),
            _ => None,
        })
        .collect();
    while let Some(obj) = work.pop() {
        if !visited.insert(obj) {
            continue;
        }
        let group = state.alias_group(obj);
        for &alias in &group {
            if visited.insert(alias) {
                work.push(alias);
            }
        }
        let children: Vec<usize> = state
            .fields
            .iter()
            .filter_map(|((o, _), val)| {
                if group.contains(o) {
                    match val {
                        SymVal::Obj(child) => Some(*child),
                        _ => None,
                    }
                } else {
                    None
                }
            })
            .collect();
        for child in children {
            if !visited.contains(&child) {
                work.push(child);
            }
        }
    }
    if !visited.is_empty() {
        state.deep_mutation = true;
    }
    for obj in visited {
        state.invalidate_alias_group_fields(obj);
    }
}

pub(super) fn initialize_return_fields(
    return_fields: &HashMap<usize, LinExpr>,
    inputs: &HashMap<usize, EffectInput>,
    state: &mut SymState,
    snapshot: &SymState,
    arg_vals: &[SymVal],
    ret_obj: usize,
) {
    for (&off, expr) in return_fields {
        if let Some(l) = substitute_effect(expr, snapshot, inputs, arg_vals) {
            state.fields.insert((ret_obj, off), SymVal::Lin(l));
        }
    }
}
