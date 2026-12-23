mod expr;
mod stmt;
mod summary;

use std::collections::{BTreeMap, HashMap, HashSet};

use crate::diagnostics::{CompileError, Span};
use crate::prover::linear::{Form, LinExpr, LinIneq};
use crate::prover::report::{ObligationStatus, ProofObligation, VerificationReport};
use crate::prover::solver::{prove_implication, ProveOutcome};
use crate::prover::VerifyMode;
use crate::sema::ir::{StructLayout, TContract, TFuncRef, TFunction, TStmt};
use crate::syntax::ast::Type;

pub(crate) use summary::FnSymSummary;

pub(crate) fn compute_summaries(
    program: &crate::sema::ir::CheckedProgram,
    registry: &HashMap<String, TFuncRef>,
    layouts: &HashMap<String, StructLayout>,
) -> HashMap<String, FnSymSummary> {
    summary::compute_summaries(program, registry, layouts)
}

#[derive(Debug, Clone)]
pub(super) enum SymVal {
    Lin(LinExpr),
    Bool(Form),
    /// Exact structural identity of a wrapping `int` term whose intermediate
    /// result may overflow i64. Equal keys denote the same pure expression.
    Term(String),
    /// Slice with symbolic length `len >= 0`
    Slice(LinExpr),
    /// Statically known null pointer
    Null,
    /// Statically known non-null pointer
    NonNull,
    /// Pointer to a tracked struct object (stable identity shared by aliases)
    Obj(usize),
    Opaque,
}

#[derive(Debug, Clone)]
pub(super) struct SymState {
    pub env: HashMap<usize, SymVal>,
    pub path_conds: Vec<Form>,
    pub has_opaque_assumption: bool,
    pub terminated: bool,
    pub known_null: HashSet<usize>,
    pub non_null: HashSet<usize>,
    /// Symbolic field facts keyed by `(object_identity, field_offset)`.
    /// All aliases of the same pointer carry the same object identity.
    pub fields: HashMap<(usize, usize), SymVal>,
}

impl SymState {
    pub(super) fn new() -> Self {
        Self {
            env: HashMap::new(),
            path_conds: Vec::new(),
            has_opaque_assumption: false,
            terminated: false,
            known_null: HashSet::new(),
            non_null: HashSet::new(),
            fields: HashMap::new(),
        }
    }

    pub(super) fn set_null_info(&mut self, slot: usize, val: &SymVal) {
        self.known_null.remove(&slot);
        self.non_null.remove(&slot);
        match val {
            SymVal::Null => {
                self.known_null.insert(slot);
            }
            SymVal::NonNull | SymVal::Slice(_) => {
                self.non_null.insert(slot);
            }
            _ => {}
        }
    }

    pub(super) fn assume(&mut self, form: Form) {
        if form.has_opaque() {
            self.has_opaque_assumption = true;
        }
        match form {
            Form::True | Form::Opaque => {}
            other => self.path_conds.push(other),
        }
    }
}

pub(crate) fn verify_function(
    func: &mut TFunction,
    registry: &HashMap<String, TFuncRef>,
    layouts: &HashMap<String, StructLayout>,
    summaries: &HashMap<String, FnSymSummary>,
    mode: VerifyMode,
    report: &mut VerificationReport,
) -> Result<(), CompileError> {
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
        summaries,
        mode,
        report,
        next_sym: 0,
        sym_names: HashMap::new(),
        loop_stack: Vec::new(),
        summary_mode: false,
        summary_exits: Vec::new(),
    };

    let mut state = SymState::new();
    for (pname, slot, pty) in &func.params {
        let val = verifier.fresh_sym_for_type(pname.clone(), pty, &mut state);
        state.env.insert(*slot, val);
    }

    for req in &func.requires {
        let form = verifier.eval_bool_pure(&req.expr, &state);
        state.assume(form);
    }

    verifier.verify_stmts(&mut func.body, &mut state)
}

pub(super) struct FnVerifier<'a> {
    pub fn_name: String,
    pub file: String,
    pub source: String,
    pub slot_names: Vec<String>,
    pub slot_types: Vec<Type>,
    pub ensures: Vec<TContract>,
    pub result_slot: Option<usize>,
    pub registry: &'a HashMap<String, TFuncRef>,
    pub layouts: &'a HashMap<String, StructLayout>,
    pub summaries: &'a HashMap<String, FnSymSummary>,
    pub mode: VerifyMode,
    pub report: &'a mut VerificationReport,
    pub next_sym: usize,
    pub sym_names: HashMap<usize, String>,
    pub loop_stack: Vec<(Vec<TContract>, Option<TStmt>)>,
    pub summary_mode: bool,
    pub summary_exits: Vec<(SymState, Option<SymVal>)>,
}

impl<'a> FnVerifier<'a> {
    pub(super) fn fresh_sym(&mut self, name: String) -> usize {
        let id = self.next_sym;
        self.next_sym += 1;
        self.sym_names.insert(id, name);
        id
    }

    pub(super) fn fresh_sym_for_type(
        &mut self,
        name: String,
        ty: &Type,
        state: &mut SymState,
    ) -> SymVal {
        match ty {
            Type::Int | Type::Enum(_, _) => {
                let sym = self.fresh_sym(name);
                let v = LinExpr::var(sym);
                // Machine `int` is wrapping i64: every fresh value lies in [i64::MIN, i64::MAX].
                if let Some(lo) = LinExpr::constant(i64::MIN as i128).sub(&v) {
                    state.assume(Form::Le(LinIneq { expr: lo }));
                }
                if let Some(hi) = v.sub(&LinExpr::constant(i64::MAX as i128)) {
                    state.assume(Form::Le(LinIneq { expr: hi }));
                }
                SymVal::Lin(v)
            }
            Type::U8 => {
                let sym = self.fresh_sym(name);
                if let Some(neg_v) = LinExpr::var(sym).scale(-1) {
                    state.assume(Form::Le(LinIneq { expr: neg_v }));
                }
                if let Some(ub) = LinExpr::var(sym).sub(&LinExpr::constant(255)) {
                    state.assume(Form::Le(LinIneq { expr: ub }));
                }
                SymVal::Lin(LinExpr::var(sym))
            }
            Type::Slice(inner) => {
                let len_sym = self.fresh_sym(format!("{}.len", name));
                let len = LinExpr::var(len_sym);
                if let Some(neg_l) = len.scale(-1) {
                    state.assume(Form::Le(LinIneq { expr: neg_l }));
                }
                // A live buffer of `len` elements must satisfy len * elem_size <= i64::MAX.
                let elem_size = inner.size_bytes_with(self.layouts).max(1) as i128;
                let max_len = (i64::MAX as i128) / elem_size;
                if let Some(ub) = len.sub(&LinExpr::constant(max_len)) {
                    state.assume(Form::Le(LinIneq { expr: ub }));
                }
                SymVal::Slice(len)
            }
            Type::Pointer(inner) if matches!(inner.as_ref(), Type::Struct(_, _)) => {
                let obj = self.fresh_sym(format!("__obj_{}", name));
                self.init_object_fields(obj, inner, state, 0);
                SymVal::Obj(obj)
            }
            Type::Bool => SymVal::Bool(Form::Opaque),
            _ => SymVal::Opaque,
        }
    }

    pub(super) fn struct_layout_key(ty: &Type) -> Option<String> {
        match ty {
            Type::Struct(Some(m), name) => Some(format!("{}::{}", m, name)),
            _ => None,
        }
    }

    pub(super) fn init_object_fields(
        &mut self,
        obj: usize,
        ty: &Type,
        state: &mut SymState,
        depth: usize,
    ) {
        let Some(key) = Self::struct_layout_key(ty) else {
            return;
        };
        let Some(layout) = self.layouts.get(&key).cloned() else {
            return;
        };
        for (fname, fty, offset) in layout.fields {
            let val = match &fty {
                Type::Int | Type::Enum(_, _) | Type::U8 | Type::Slice(_) => {
                    let sym_name = format!("__field_{}_{}", obj, fname);
                    if matches!(fty, Type::Slice(_)) {
                        self.fresh_sym_for_type(sym_name, &fty, state)
                    } else if matches!(fty, Type::Int | Type::Enum(_, _)) {
                        let s = self.fresh_sym(sym_name);
                        let v = LinExpr::var(s);
                        if let Some(lo) = LinExpr::constant(i64::MIN as i128).sub(&v) {
                            state.assume(Form::Le(LinIneq { expr: lo }));
                        }
                        if let Some(hi) = v.sub(&LinExpr::constant(i64::MAX as i128)) {
                            state.assume(Form::Le(LinIneq { expr: hi }));
                        }
                        SymVal::Lin(v)
                    } else {
                        let s = self.fresh_sym(sym_name);
                        let v = LinExpr::var(s);
                        if let Some(neg_v) = v.scale(-1) {
                            state.assume(Form::Le(LinIneq { expr: neg_v }));
                        }
                        if let Some(ub) = v.sub(&LinExpr::constant(255)) {
                            state.assume(Form::Le(LinIneq { expr: ub }));
                        }
                        SymVal::Lin(v)
                    }
                }
                Type::Pointer(inner) if matches!(inner.as_ref(), Type::Struct(_, _)) && depth < 2 => {
                    let child = self.fresh_sym(format!("__obj_field_{}_{}", obj, fname));
                    self.init_object_fields(child, inner, state, depth + 1);
                    SymVal::Obj(child)
                }
                _ => SymVal::Opaque,
            };
            state.fields.insert((obj, offset), val);
        }
    }

    pub(super) fn format_model(&self, model: &BTreeMap<usize, i64>) -> Vec<(String, i64)> {
        let mut out = Vec::new();
        for (&sym_id, &val) in model {
            if let Some(name) = self.sym_names.get(&sym_id) {
                if !name.starts_with("__") {
                    out.push((name.clone(), val));
                }
            }
        }
        out
    }

    pub(super) fn merge_branches(
        &mut self,
        state: &mut SymState,
        cond_form: &Form,
        then_s: SymState,
        else_s: SymState,
    ) {
        match (then_s.terminated, else_s.terminated) {
            (true, true) => state.terminated = true,
            (true, false) => *state = else_s,
            (false, true) => *state = then_s,
            (false, false) => {
                let mut all_slots: Vec<usize> = then_s
                    .env
                    .keys()
                    .chain(else_s.env.keys())
                    .copied()
                    .collect::<HashSet<usize>>()
                    .into_iter()
                    .collect();
                all_slots.sort_unstable();

                let mut then_eqs: Vec<Form> = Vec::new();
                let mut else_eqs: Vec<Form> = Vec::new();
                let mut changed_lin_count = 0usize;

                for slot in all_slots {
                    let tval = then_s.env.get(&slot);
                    let eval = else_s.env.get(&slot);
                    let changed = match (tval, eval) {
                        (Some(SymVal::Lin(a)), Some(SymVal::Lin(b))) => a != b,
                        (Some(SymVal::Term(a)), Some(SymVal::Term(b))) => a != b,
                        (Some(SymVal::Slice(a)), Some(SymVal::Slice(b))) => a != b,
                        (Some(SymVal::NonNull), Some(SymVal::NonNull)) => false,
                        (Some(SymVal::Null), Some(SymVal::Null)) => false,
                        (Some(SymVal::Obj(a)), Some(SymVal::Obj(b))) => a != b,
                        (None, None) => false,
                        _ => true,
                    };
                    if changed {
                        let name = self
                            .slot_names
                            .get(slot)
                            .cloned()
                            .unwrap_or_else(|| format!("__slot_{}", slot));
                        let slot_ty = self.slot_types.get(slot).cloned().unwrap_or(Type::Void);
                        let fresh_val = self.fresh_sym_for_type(name, &slot_ty, state);
                        if let (
                            SymVal::Lin(ref new_l),
                            Some(SymVal::Lin(a)),
                            Some(SymVal::Lin(b)),
                        ) = (&fresh_val, tval, eval)
                        {
                            changed_lin_count += 1;
                            if let (Some(d1), Some(d2)) = (new_l.sub(a), a.sub(new_l)) {
                                then_eqs.push(Form::And(
                                    Box::new(Form::Le(LinIneq { expr: d1 })),
                                    Box::new(Form::Le(LinIneq { expr: d2 })),
                                ));
                            }
                            if let (Some(d1), Some(d2)) = (new_l.sub(b), b.sub(new_l)) {
                                else_eqs.push(Form::And(
                                    Box::new(Form::Le(LinIneq { expr: d1 })),
                                    Box::new(Form::Le(LinIneq { expr: d2 })),
                                ));
                            }
                        }
                        state.env.insert(slot, fresh_val);
                    }
                }

                // Preserve branch-correlated linear equalities when small (avoids DNF blowup)
                let existing_ors = state
                    .path_conds
                    .iter()
                    .filter(|f| matches!(f, Form::Or(_, _)))
                    .count();
                if changed_lin_count > 0
                    && changed_lin_count <= 4
                    && existing_ors < 6
                    && !then_eqs.is_empty()
                    && !else_eqs.is_empty()
                {
                    let mut t_conj = conjoin_forms(then_eqs);
                    let mut e_conj = conjoin_forms(else_eqs);
                    if !cond_form.has_opaque() && !matches!(cond_form, Form::True | Form::False) {
                        t_conj = Form::And(Box::new(cond_form.clone()), Box::new(t_conj));
                        e_conj = Form::And(Box::new(cond_form.negate()), Box::new(e_conj));
                    }
                    state.assume(Form::Or(Box::new(t_conj), Box::new(e_conj)));
                }

                state.known_null = then_s
                    .known_null
                    .intersection(&else_s.known_null)
                    .copied()
                    .collect();
                state.non_null = then_s
                    .non_null
                    .intersection(&else_s.non_null)
                    .copied()
                    .collect();

                // Merge object field facts: keep only values identical on both branches;
                // incompatible or missing facts are invalidated.
                let mut merged_fields = HashMap::new();
                for (key, tval) in &then_s.fields {
                    if let Some(eval) = else_s.fields.get(key) {
                        if symval_structurally_eq(tval, eval) {
                            merged_fields.insert(*key, tval.clone());
                        }
                    }
                }
                state.fields = merged_fields;
            }
        }
    }

    pub(super) fn havoc_slots(&mut self, state: &mut SymState, slots: &HashSet<usize>) {
        let mut sorted: Vec<usize> = slots.iter().copied().collect();
        sorted.sort_unstable();
        for slot in sorted {
            state.known_null.remove(&slot);
            state.non_null.remove(&slot);
            let name = self
                .slot_names
                .get(slot)
                .cloned()
                .unwrap_or_else(|| format!("__slot_{}", slot));
            let slot_ty = self.slot_types.get(slot).cloned().unwrap_or(Type::Void);
            let val = self.fresh_sym_for_type(name, &slot_ty, state);
            state.env.insert(slot, val);
        }
    }

    pub(super) fn record(
        &mut self,
        kind: &str,
        desc: &str,
        span: Span,
        status: ObligationStatus,
        ce: Option<Vec<(String, i64)>>,
    ) {
        self.report.obligations.push(ProofObligation {
            function: self.fn_name.clone(),
            kind: kind.to_string(),
            description: desc.to_string(),
            file: self.file.clone(),
            line: span.line,
            status,
            counterexample: ce,
        });
    }

    pub(super) fn check_obligation(
        &mut self,
        kind: &str,
        raw_text: &str,
        span: Span,
        state: &SymState,
        goal: &Form,
        runtime_flag: &mut bool,
        err_code: &'static str,
    ) -> Result<(), CompileError> {
        match prove_implication(&state.path_conds, state.has_opaque_assumption, goal) {
            ProveOutcome::Proven => {
                self.record(kind, raw_text, span, ObligationStatus::Proven, None);
                Ok(())
            }
            ProveOutcome::Disproven(model) => {
                // A precondition violation that depends on unconstrained struct
                // fields of a borrowed object is not a concrete caller-side proof:
                // Hybrid mode emits a real runtime check with a diagnostic instead.
                if err_code == "E0402"
                    && self.mode == VerifyMode::Hybrid
                    && model.keys().any(|k| {
                        self.sym_names
                            .get(k)
                            .map(|n| n.starts_with("__field_") || n.starts_with("__obj"))
                            .unwrap_or(false)
                    })
                {
                    *runtime_flag = true;
                    self.record(kind, raw_text, span, ObligationStatus::RuntimeChecked, None);
                    return Ok(());
                }
                let ce = self.format_model(&model);
                self.record(
                    kind,
                    raw_text,
                    span,
                    ObligationStatus::Disproven,
                    Some(ce.clone()),
                );
                Err(CompileError::with_span(
                    err_code,
                    &self.file,
                    &self.source,
                    span,
                    format!("{} '{}' disproven in '{}'", kind, raw_text, self.fn_name),
                )
                .with_counterexample(ce)
                .with_hint(
                    "fix the logic or strengthen preconditions to eliminate the counterexample",
                ))
            }
            ProveOutcome::Unknown => {
                if self.mode == VerifyMode::Strict {
                    return Err(CompileError::with_span(
                        err_code,
                        &self.file,
                        &self.source,
                        span,
                        format!(
                            "{} '{}' could not be statically proven in strict mode",
                            kind, raw_text
                        ),
                    )
                    .with_hint("simplify to linear integer arithmetic or run without --strict"));
                }
                *runtime_flag = true;
                self.record(kind, raw_text, span, ObligationStatus::RuntimeChecked, None);
                Ok(())
            }
        }
    }
}

pub(super) fn symval_structurally_eq(a: &SymVal, b: &SymVal) -> bool {
    match (a, b) {
        (SymVal::Lin(x), SymVal::Lin(y)) => x == y,
        (SymVal::Term(x), SymVal::Term(y)) => x == y,
        (SymVal::Slice(x), SymVal::Slice(y)) => x == y,
        (SymVal::Null, SymVal::Null) => true,
        (SymVal::NonNull, SymVal::NonNull) => true,
        (SymVal::Opaque, SymVal::Opaque) => true,
        (SymVal::Obj(x), SymVal::Obj(y)) => x == y,
        _ => false,
    }
}

fn conjoin_forms(forms: Vec<Form>) -> Form {
    let mut iter = forms.into_iter();
    let Some(mut acc) = iter.next() else {
        return Form::True;
    };
    for f in iter {
        acc = Form::And(Box::new(acc), Box::new(f));
    }
    acc
}
