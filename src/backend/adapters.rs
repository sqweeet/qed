//! Functions that stand between QED function values and C.
//!
//! QED passes every integer in 64 bits. C leaves the upper bits of an `int`,
//! `bool` or `uint8_t` undefined, in the parameters of a callback as well as in
//! the result of a C function called through a function value. An adapter
//! clears them. It is ordinary typed IR, so every backend compiles it.
//!
//! Apple ARM64 also packs such parameters when they are on the stack. A call
//! through a function value knows only the QED types, so an adapter calls the C
//! function by its name. The other way round the C backend reads the parameters
//! with the types of `CheckedProgram::callbacks`.
use std::collections::{HashMap, HashSet};

use crate::diagnostics::Span;
use crate::sema::externs::{as_c, as_value, is_narrow};
use crate::sema::ir::{CheckedProgram, StructLayout, TExpr, TExprKind, TFuncRef, TFunction, TStmt};
use crate::sema::visit::exprs_mut;
use crate::syntax::ast::{BinOp, Type};

/// Function keys start with their module: `m3::name`.
fn module(key: &str) -> &str {
    key.split("::").next().unwrap_or(key)
}

pub fn add_adapters(program: &mut CheckedProgram) {
    let mut adapters = Adapters {
        registry: &program.func_registry,
        layouts: &program.struct_layouts,
        for_c: HashSet::new(),
        module: String::new(),
        made: HashMap::new(),
        functions: Vec::new(),
        callbacks: HashMap::new(),
    };
    for f in program.functions.iter_mut().chain(&mut program.tests) {
        adapters.module = module(&f.key).to_string();
        exprs_mut(&mut f.body, &mut |e| adapters.expr(e));
    }
    program.callbacks = adapters.callbacks;
    program.functions.append(&mut adapters.functions);
}

struct Adapters<'a> {
    registry: &'a HashMap<String, TFuncRef>,
    layouts: &'a HashMap<String, StructLayout>,
    /// C functions that go back to C as they are.
    for_c: HashSet<*const TExpr>,
    /// The module of the function at hand.
    module: String,
    /// Adapter symbols by target and declared parameter types.
    made: HashMap<(&'a str, Vec<Type>), String>,
    functions: Vec<TFunction>,
    callbacks: HashMap<String, Vec<Type>>,
}

impl<'a> Adapters<'a> {
    fn expr(&mut self, e: &mut TExpr) {
        if self.for_c.remove(&std::ptr::from_ref::<TExpr>(e)) {
            return;
        }
        match &mut e.kind {
            TExprKind::Call { callee_key, args, .. } => {
                let Some(callee) = self.registry.get(callee_key).filter(|f| f.is_extern) else { return };
                for arg in args.iter_mut().skip(callee.param_types.len()) {
                    self.variadic(arg);
                }
                for (arg, declared) in args.iter_mut().zip(&callee.param_types) {
                    let (TExprKind::FuncRef { target_sym }, Type::Fn { params, .. }) = (&mut arg.kind, declared) else {
                        continue;
                    };
                    if params.iter().any(is_narrow) {
                        *target_sym = self.adapter(target_sym, params);
                    }
                }
            }
            TExprKind::FuncRef { target_sym } => {
                let ret = self.target(target_sym).filter(|(_, f)| f.is_extern).map(|(_, f)| (f.ret_is_i32, &f.return_type));
                if matches!(ret, Some((true, _) | (_, Type::Bool | Type::U8 | Type::Narrow(_)))) {
                    *target_sym = self.adapter(target_sym, &[]);
                }
            }
            _ => {}
        }
    }

    /// Nothing declares what C passes to a function it got behind `...`: these
    /// are the types of the function itself.
    fn variadic(&mut self, arg: &mut TExpr) {
        let place = std::ptr::from_ref::<TExpr>(arg);
        let TExprKind::FuncRef { target_sym } = &mut arg.kind else { return };
        let Some((_, f)) = self.target(target_sym) else { return };
        if f.is_extern {
            self.for_c.insert(place);
        } else if f.param_types.iter().any(is_narrow) && !f.param_types.iter().any(|t| t.is_value_aggregate(self.layouts)) {
            *target_sym = self.adapter(target_sym, &f.param_types);
        }
    }

    /// Modules may declare one C function differently. Each gets what it
    /// declared; the order of the map must not decide.
    fn target(&self, sym: &str) -> Option<(&'a String, &'a TFuncRef)> {
        let same = self.registry.iter().filter(|(_, f)| f.target_sym == sym);
        same.min_by_key(|(key, _)| (module(key) != self.module, *key))
    }

    /// `declared` holds the C parameter types, or nothing when QED is the caller.
    fn adapter(&mut self, sym: &str, declared: &[Type]) -> String {
        let Some((key, target)) = self.target(sym) else { return sym.to_string() };
        let id = (key.as_str(), declared.to_vec());
        if let Some(made) = self.made.get(&id) {
            return made.clone();
        }
        let span = Span::dummy();
        let expr = |kind, ty: &Type| TExpr { kind, ty: ty.clone(), span };
        let mut slot_types = Vec::new();
        let mut args = Vec::new();
        for (slot, ty) in target.param_types.iter().enumerate() {
            let ty = if target.is_extern { as_value(ty) } else { ty.clone() };
            let narrow = declared.get(slot).filter(|d| is_narrow(d));
            let raw = if narrow.is_some() { Type::Int } else { ty.clone() };
            let load = expr(TExprKind::LoadLocal(slot), &raw);
            slot_types.push(raw);
            let int = |v| expr(TExprKind::IntLit(v), &Type::Int);
            let binary = |op, lhs, rhs, ty: &Type| {
                expr(TExprKind::Binary { op, lhs: Box::new(lhs), rhs: Box::new(rhs), check_div_zero: false }, ty)
            };
            let cast = |value: TExpr, to: &Type| {
                let from_ty = value.ty.clone();
                expr(TExprKind::Cast { expr: Box::new(value), from_ty, to_ty: to.clone() }, to)
            };
            args.push(match narrow {
                Some(c @ (Type::Narrow(_) | Type::U8 | Type::Enum(..))) => {
                    let value = cast(load, &as_c(c));
                    if ty == value.ty { value } else { cast(value, &ty) }
                }
                Some(_) => binary(BinOp::Neq, binary(BinOp::BitAnd, load, int(255), &Type::Int), int(0), &Type::Bool),
                None => load,
            });
        }
        let call = expr(
            TExprKind::Call {
                target_sym: sym.to_string(),
                callee_key: key.clone(),
                args,
                ret_is_i32: target.ret_is_i32,
                by_index: false,
                runtime_requires: Vec::new(),
            },
            &target.return_type,
        );
        let body = if target.return_type == Type::Void {
            vec![TStmt::Expr(call)]
        } else {
            vec![TStmt::Return { value: Some(call), span, runtime_ensures: Vec::new() }]
        };
        let name = format!("__callback_{}", self.functions.len());
        let sym_name = format!("_qed{name}");
        let slot_names: Vec<String> = (0..slot_types.len()).map(|i| format!("p{i}")).collect();
        if !declared.is_empty() {
            self.callbacks.insert(sym_name.clone(), declared.to_vec());
        }
        self.functions.push(TFunction {
            key: format!("m0::{name}"),
            name: format!("callback for {}", target.display_name),
            sym_name: sym_name.clone(),
            file: String::new(),
            is_library: false,
            source: String::new(),
            span,
            strict: false,
            is_entry_main: false,
            main_has_args: false,
            zero_stack: false,
            is_test: false,
            test_title: None,
            params: slot_types.iter().enumerate().map(|(i, ty)| (slot_names[i].clone(), i, ty.clone())).collect(),
            param_owned: vec![false; slot_types.len()],
            slot_names,
            slot_types,
            result_slot: None,
            return_type: target.return_type.clone(),
            requires: Vec::new(),
            ensures: Vec::new(),
            body,
        });
        self.made.insert(id, sym_name.clone());
        sym_name
    }
}
