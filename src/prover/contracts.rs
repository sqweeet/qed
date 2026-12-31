//! Contracts that are checked at run time. One can call functions with
//! contracts of their own, and those are checked too, at every level.
use std::collections::{HashMap, HashSet};

use crate::diagnostics::Span;
use crate::sema::ir::{TExpr, TExprKind, TFuncRef, TFunction, TStmt};
use crate::syntax::ast::Type;

use super::checks::set_checks;
use super::walk::each_expr_mut;

/// Contracts inside of contracts that are written out at the call.
const INLINE: usize = 3;

pub(super) struct Contracts<'a> {
    pub registry: &'a mut HashMap<String, TFuncRef>,
    /// The file of the function that gets its checks.
    pub file: String,
    /// The callees whose contracts are around the current expression.
    path: Vec<String>,
    /// Functions that check a contract and then call its function. A contract
    /// that leads back to its own function has no end when it is written out
    /// at the call, so the inner call goes to one of these. So does a call that
    /// is deep inside, or the code could grow with every level.
    pub made: Vec<TFunction>,
    names: HashSet<String>,
    in_loop: bool,
}

impl<'a> Contracts<'a> {
    pub fn new(registry: &'a mut HashMap<String, TFuncRef>) -> Self {
        Contracts { registry, file: String::new(), path: Vec::new(), made: Vec::new(), names: HashSet::new(), in_loop: false }
    }

    /// A contract that is evaluated at run time was not verified itself, so it
    /// checks everything it does.
    pub fn arm(&mut self, expr: &mut TExpr) {
        each_expr_mut(expr, &mut |e| {
            set_checks(e, &|_| true);
            self.add_requires(e, &|_| true);
        });
    }

    /// The same for a loop invariant. The memory pass leaves those as they are,
    /// so nothing would put the arguments into the checks of an inner call.
    pub fn arm_invariant(&mut self, expr: &mut TExpr) {
        self.in_loop = true;
        self.arm(expr);
        self.in_loop = false;
    }

    /// The preconditions keep the form they have in the callee, over its
    /// parameter slots. The memory pass replaces those by the evaluated
    /// arguments.
    pub fn add_requires(&mut self, expr: &mut TExpr, needed: &dyn Fn(usize) -> bool) {
        let line = expr.span.line;
        let span = expr.span;
        let TExprKind::Call { target_sym, callee_key, args, ret_is_i32, runtime_requires, .. } = &mut expr.kind else {
            return;
        };
        let Some(callee) = self.registry.get(callee_key) else { return };
        let failed: Vec<_> =
            callee.requires.iter().enumerate().filter(|(i, _)| needed(*i)).map(|(_, req)| req.clone()).collect();
        if failed.is_empty() {
            runtime_requires.clear();
            return;
        }
        let (name, params) = (callee.display_name.clone(), callee.param_types.clone());
        if self.in_loop || self.path.len() >= INLINE || self.path.contains(callee_key) {
            let checked = self.checked(target_sym, callee_key, *ret_is_i32, span);
            (*target_sym, *callee_key) = (checked.clone(), checked);
            runtime_requires.clear();
        } else {
            self.path.push(callee_key.clone());
            *runtime_requires = failed
                .into_iter()
                .map(|req| {
                    let mut cond = req.expr;
                    self.arm(&mut cond);
                    let place = format!("{}:{line}", self.file);
                    (cond, format!("precondition '{}' of '{name}' failed at {place}", req.raw_text))
                })
                .collect();
            self.path.pop();
        }
        args.iter_mut().zip(&params).for_each(|(arg, param)| pass_address(arg, param));
    }

    /// The function that checks the contract of `key` and calls it.
    fn checked(&mut self, symbol: &str, key: &str, ret_is_i32: bool, span: Span) -> String {
        let made = format!("{symbol}__qed_checked");
        if !self.names.insert(made.clone()) {
            return made;
        }
        let callee = TFuncRef {
            target_sym: made.clone(),
            is_extern: false,
            requires: Vec::new(),
            ensures: Vec::new(),
            result_slot: None,
            ..self.registry[key].clone()
        };
        self.registry.insert(made.clone(), callee.clone());
        let args = callee.param_types.iter().enumerate();
        let args = args.map(|(slot, ty)| TExpr { kind: TExprKind::LoadLocal(slot), ty: ty.clone(), span }).collect();
        let mut call = TExpr {
            kind: TExprKind::Call {
                target_sym: symbol.to_string(),
                callee_key: key.to_string(),
                args,
                ret_is_i32,
                by_index: false,
                runtime_requires: Vec::new(),
            },
            ty: callee.return_type.clone(),
            span,
        };
        let (path, in_loop) = (std::mem::take(&mut self.path), std::mem::take(&mut self.in_loop));
        self.add_requires(&mut call, &|_| true);
        (self.path, self.in_loop) = (path, in_loop);
        let slots = callee.param_names.iter().cloned().zip(0..).zip(callee.param_types.iter().cloned());
        self.made.push(TFunction {
            key: made.clone(),
            name: callee.display_name,
            sym_name: made.clone(),
            file: self.file.clone(),
            is_library: false,
            source: String::new(),
            span,
            strict: false,
            is_entry_main: false,
            main_has_args: false,
            zero_stack: false,
            is_test: false,
            test_title: None,
            params: slots.map(|((name, slot), ty)| (name, slot, ty)).collect(),
            param_owned: callee.param_owned,
            slot_names: callee.param_names,
            slot_types: callee.param_types,
            result_slot: None,
            return_type: callee.return_type,
            requires: Vec::new(),
            ensures: Vec::new(),
            body: vec![TStmt::Return { value: Some(call), span, runtime_ensures: Vec::new() }],
        });
        made
    }
}

/// The memory pass saves the arguments of such a call, because the checks read
/// them too. The receiver of `value.method()` is a place, and the callee would
/// write into the saved copy.
fn pass_address(arg: &mut TExpr, param: &Type) {
    let is_place = matches!(
        arg.kind,
        TExprKind::LoadLocal(_) | TExprKind::FieldLoad { .. } | TExprKind::IndexLoad { .. }
    );
    if is_place && arg.ty.is_value_struct() && matches!(param, Type::Pointer(_)) {
        let kind = TExprKind::Cast {
            from_ty: arg.ty.clone(),
            to_ty: param.clone(),
            expr: Box::new(arg.clone()),
        };
        *arg = TExpr { kind, ty: param.clone(), span: arg.span };
    }
}
