//! Variables of modules that can hold memory.
//!
//! The analysis knows what a call does to its arguments. So every function that
//! uses such variables, directly or through calls, gets the object with them as
//! a last, borrowed parameter for the time of the analysis, and passes it on.
//! All rules for objects then hold for these variables without further code: a
//! borrow of `names` ends with a call that may assign `names`. Afterwards the
//! parameter becomes the address of the object again.
use std::collections::{BTreeSet, HashMap};

use crate::diagnostics::CompileError;
use crate::prover::walk::{each_expr, each_stmt, run_exprs};
use crate::sema::collect::is_memory;
use crate::sema::ir::{CheckedProgram, TExpr, TExprKind, TFunction, TStmt};
use crate::sema::visit::exprs_mut;
use crate::syntax::ast::Type;

/// Slots with such a name have no name in messages.
pub(super) const PARAMETER: &str = "__qed_module_memory";

#[derive(Default)]
pub(super) struct Globals {
    /// Symbol and type of a pointer to each object.
    objects: Vec<(String, Type)>,
    /// The objects that each function uses, by its key.
    uses: HashMap<String, BTreeSet<usize>>,
}

impl Globals {
    /// Adds the parameters.
    pub fn open(program: &mut CheckedProgram) -> Result<Self, CompileError> {
        let mut globals = Self::default();
        globals.find_uses(program);
        if globals.objects.is_empty() {
            return Ok(globals);
        }
        globals.check_values(program)?;
        for func in program.functions.iter_mut().chain(&mut program.tests) {
            globals.add_parameters(func);
            if let Some(callee) = program.func_registry.get_mut(&func.key) {
                for (name, _, ty) in &func.params[callee.param_types.len()..] {
                    callee.param_types.push(ty.clone());
                    callee.param_names.push(name.clone());
                    callee.param_owned.push(false);
                }
            }
        }
        Ok(globals)
    }

    /// Takes the parameters away again. Calls that the analysis added itself
    /// go to functions without them.
    pub fn close(&self, program: &mut CheckedProgram) {
        if self.objects.is_empty() {
            return;
        }
        for func in program.functions.iter_mut().chain(&mut program.tests) {
            let used: Vec<usize> = self.uses.get(&func.key).into_iter().flatten().copied().collect();
            let own = func.params.split_off(func.params.len() - used.len());
            func.param_owned.truncate(func.params.len());
            if let Some(callee) = program.func_registry.get_mut(&func.key) {
                callee.param_types.truncate(func.params.len());
                callee.param_names.truncate(func.params.len());
                callee.param_owned.truncate(func.params.len());
            }
            exprs_mut(&mut func.body, &mut |e| match &mut e.kind {
                TExprKind::LoadLocal(slot) => {
                    if let Some(at) = own.iter().position(|(_, own, _)| own == slot) {
                        e.kind = TExprKind::FuncRef { target_sym: self.objects[used[at]].0.clone() };
                    }
                }
                TExprKind::Call { callee_key, args, .. } => {
                    let extra = self.uses.get(callee_key).map_or(0, BTreeSet::len);
                    args.truncate(args.len() - extra);
                }
                _ => {}
            });
        }
    }

    fn find_uses(&mut self, program: &CheckedProgram) {
        let mut calls: Vec<(&str, Vec<&str>)> = Vec::new();
        for func in program.functions.iter().chain(&program.tests) {
            let (mut used, mut callees) = (BTreeSet::new(), Vec::new());
            each_expr_in(&func.body, &mut |e| match &e.kind {
                TExprKind::FuncRef { target_sym } if is_memory(&e.ty) => {
                    let known = self.objects.iter().position(|(sym, _)| sym == target_sym);
                    used.insert(known.unwrap_or_else(|| {
                        self.objects.push((target_sym.clone(), e.ty.clone()));
                        self.objects.len() - 1
                    }));
                }
                TExprKind::Call { callee_key, .. } => callees.push(callee_key.as_str()),
                _ => {}
            });
            self.uses.insert(func.key.clone(), used);
            calls.push((&func.key, callees));
        }
        let mut changed = !self.objects.is_empty();
        while changed {
            changed = false;
            for (key, callees) in &calls {
                let more: BTreeSet<usize> =
                    callees.iter().filter_map(|key| self.uses.get(*key)).flatten().copied().collect();
                let used = self.uses.get_mut(*key).expect("every function has an entry");
                let before = used.len();
                used.extend(more);
                changed |= used.len() > before;
            }
        }
    }

    /// Nobody knows when a function value runs, so nothing could protect the
    /// borrows of its callers.
    fn check_values(&self, program: &CheckedProgram) -> Result<(), CompileError> {
        let users: HashMap<&str, &TFunction> = program
            .functions
            .iter()
            .filter(|f| self.uses.get(&f.key).is_some_and(|used| !used.is_empty()))
            .map(|f| (f.sym_name.as_str(), f))
            .collect();
        for func in program.functions.iter().chain(&program.tests) {
            let mut found = None;
            each_expr_in(&func.body, &mut |e| {
                if let TExprKind::FuncRef { target_sym } = &e.kind {
                    if let Some(user) = users.get(target_sym.as_str()) {
                        found.get_or_insert((e.span, user.name.clone()));
                    }
                }
            });
            if let Some((span, name)) = found {
                let what = if is_named(&name) { format!("'{name}'") } else { "this function".to_string() };
                let message = format!("{what} uses variables of a module that hold memory, so it cannot be a value");
                return Err(CompileError::with_span("E0406", &func.file, &func.source, span, message)
                    .with_hint("call it by its name, or pass it what it needs as an argument"));
            }
        }
        Ok(())
    }

    fn add_parameters(&self, func: &mut TFunction) {
        let used = &self.uses[&func.key];
        let first = func.slot_types.len();
        for &object in used {
            let ty = self.objects[object].1.clone();
            func.params.push((PARAMETER.to_string(), func.slot_types.len(), ty.clone()));
            func.param_owned.resize(func.params.len(), false);
            func.slot_names.push(PARAMETER.to_string());
            func.slot_types.push(ty);
        }
        let slot = |object: &usize| first + used.iter().position(|o| o == object).expect("a caller uses the same");
        exprs_mut(&mut func.body, &mut |e| match &mut e.kind {
            TExprKind::FuncRef { target_sym } if is_memory(&e.ty) => {
                let object = self.objects.iter().position(|(sym, _)| sym == target_sym);
                e.kind = TExprKind::LoadLocal(slot(&object.expect("found before")));
            }
            TExprKind::Call { callee_key, args, .. } => {
                for object in self.uses.get(callee_key).into_iter().flatten() {
                    let (kind, ty) = (TExprKind::LoadLocal(slot(object)), self.objects[*object].1.clone());
                    args.push(TExpr { kind, ty, span: e.span });
                }
            }
            _ => {}
        });
    }
}

/// False for the functions that the compiler makes from function values.
pub(super) fn is_named(name: &str) -> bool {
    !name.contains("__qed_")
}

/// Every expression that may run, with the contracts that do.
pub(super) fn each_expr_in<'a>(stmts: &'a [TStmt], f: &mut dyn FnMut(&'a TExpr)) {
    each_stmt(stmts, &mut |stmt| run_exprs(stmt, &mut |e| each_expr(e, f)));
}
