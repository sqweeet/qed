mod expr;
mod stmt;

use std::collections::{BTreeMap, HashMap, HashSet};

use crate::diagnostics::{CompileError, Span};
use crate::prover::linear::{Form, LinExpr};
use crate::prover::report::{ObligationStatus, ProofObligation, VerificationReport};
use crate::prover::solver::{prove_implication, ProveOutcome};
use crate::prover::VerifyMode;
use crate::sema::ir::{TContract, TFuncRef, TFunction};
use crate::syntax::ast::Type;

#[derive(Debug, Clone)]
pub(super) enum SymVal {
    Lin(LinExpr),
    Bool(Form),
    /// Slice with symbolic length `len >= 0`
    Slice(LinExpr),
    /// Statically known null pointer
    Null,
    /// Statically known non-null pointer
    NonNull,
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

pub fn verify_function(
    func: &mut TFunction,
    registry: &HashMap<String, TFuncRef>,
    mode: VerifyMode,
    report: &mut VerificationReport,
) -> Result<(), CompileError> {
    let mut verifier = FnVerifier {
        fn_name: func.name.clone(),
        file: func.file.clone(),
        source: func.source.clone(),
        slot_names: func.slot_names.clone(),
        ensures: func.ensures.clone(),
        result_slot: func.result_slot,
        registry,
        mode,
        report,
        next_sym: 0,
        sym_names: HashMap::new(),
    };

    let mut state = SymState::new();
    for (pname, slot, pty) in &func.params {
        let val = match pty {
            Type::Int | Type::U8 | Type::Enum(_, _) => {
                let sym = verifier.fresh_sym(pname.clone());
                if *pty == Type::U8 {
                    // u8 is always in [0, 255]
                    if let Some(neg_v) = LinExpr::var(sym).scale(-1) {
                        state.assume(Form::Le(crate::prover::linear::LinIneq { expr: neg_v }));
                    }
                    if let Some(ub) = LinExpr::var(sym).sub(&LinExpr::constant(255)) {
                        state.assume(Form::Le(crate::prover::linear::LinIneq { expr: ub }));
                    }
                }
                SymVal::Lin(LinExpr::var(sym))
            }
            Type::Slice(_) => {
                let len_sym = verifier.fresh_sym(format!("{}.len", pname));
                // Slice length is always >= 0
                if let Some(neg_l) = LinExpr::var(len_sym).scale(-1) {
                    state.assume(Form::Le(crate::prover::linear::LinIneq { expr: neg_l }));
                }
                SymVal::Slice(LinExpr::var(len_sym))
            }
            Type::Bool => SymVal::Bool(Form::Opaque),
            _ => SymVal::Opaque,
        };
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
    pub ensures: Vec<TContract>,
    pub result_slot: Option<usize>,
    pub registry: &'a HashMap<String, TFuncRef>,
    pub mode: VerifyMode,
    pub report: &'a mut VerificationReport,
    pub next_sym: usize,
    pub sym_names: HashMap<usize, String>,
}

impl<'a> FnVerifier<'a> {
    pub(super) fn fresh_sym(&mut self, name: String) -> usize {
        let id = self.next_sym;
        self.next_sym += 1;
        self.sym_names.insert(id, name);
        id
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
        then_s: SymState,
        else_s: SymState,
    ) {
        match (then_s.terminated, else_s.terminated) {
            (true, true) => state.terminated = true,
            (true, false) => *state = else_s,
            (false, true) => *state = then_s,
            (false, false) => {
                let all_slots: HashSet<usize> = then_s
                    .env
                    .keys()
                    .chain(else_s.env.keys())
                    .copied()
                    .collect();
                for slot in all_slots {
                    let changed = match (then_s.env.get(&slot), else_s.env.get(&slot)) {
                        (Some(SymVal::Lin(a)), Some(SymVal::Lin(b))) => a != b,
                        (None, None) => false,
                        _ => true,
                    };
                    if changed {
                        let name = self
                            .slot_names
                            .get(slot)
                            .cloned()
                            .unwrap_or_else(|| format!("__slot_{}", slot));
                        let sym = self.fresh_sym(name);
                        let is_int = matches!(then_s.env.get(&slot), Some(SymVal::Lin(_)))
                            || matches!(else_s.env.get(&slot), Some(SymVal::Lin(_)));
                        state.env.insert(
                            slot,
                            if is_int {
                                SymVal::Lin(LinExpr::var(sym))
                            } else {
                                SymVal::Opaque
                            },
                        );
                    }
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
            }
        }
    }

    pub(super) fn havoc_slots(&mut self, state: &mut SymState, slots: &HashSet<usize>) {
        for &slot in slots {
            state.known_null.remove(&slot);
            state.non_null.remove(&slot);
            let name = self
                .slot_names
                .get(slot)
                .cloned()
                .unwrap_or_else(|| format!("__slot_{}", slot));
            let is_int = matches!(state.env.get(&slot), Some(SymVal::Lin(_)));
            let sym = self.fresh_sym(name);
            state.env.insert(
                slot,
                if is_int {
                    SymVal::Lin(LinExpr::var(sym))
                } else {
                    SymVal::Opaque
                },
            );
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
