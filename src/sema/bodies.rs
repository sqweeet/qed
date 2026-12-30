//! Checks the bodies of functions and tests.
use std::collections::HashMap;

use crate::diagnostics::{CompileError, Span};
use crate::syntax::ast::{Block, FunctionDecl, TestDecl, Type};
use crate::syntax::captures::{captures, Scope};
use crate::syntax::loader::{LoadedModule, Program};

use super::checker::{key::check_keys, FnChecker, Tables};
use super::ir::*;
use super::mono;

/// Checks everything and reports the first error of every function.
pub(super) fn check_all_bodies(
    program: &Program,
    tables: &Tables,
    registry: &HashMap<String, TFuncRef>,
) -> Result<(Vec<TFunction>, Vec<TFunction>), CompileError> {
    // The functions of a map would repeat these errors.
    if let Some(error) = CompileError::all(check_keys(program, tables)) {
        return Err(error);
    }
    let (mut functions, mut tests, mut errors) = (Vec::new(), Vec::new(), Vec::new());
    for module in &program.modules {
        for func in &module.ast.functions {
            match check_function(module, tables, registry, func) {
                Ok(func) => functions.push(func),
                Err(error) => errors.push(error),
            }
        }
        for (index, test) in module.ast.tests.iter().enumerate() {
            match check_test(module, tables, index, test) {
                Ok(test) => tests.push(test),
                Err(error) => errors.push(error),
            }
        }
    }
    match CompileError::all(errors) {
        Some(error) => Err(error),
        None => Ok((functions, tests)),
    }
}

fn check_function(
    module: &LoadedModule,
    tables: &Tables,
    registry: &HashMap<String, TFuncRef>,
    func: &FunctionDecl,
) -> Result<TFunction, CompileError> {
    let sig = &tables.sigs[module.id][&func.name];
    let fref = &registry[&sig.key];
    let returns = sig.return_type != Type::Void;

    let mut checker = FnChecker::new(module, tables, &func.name, sig.return_type.clone());
    if tables.generics.closures.holders.contains(&(module.id, func.name.clone())) {
        checker.captures = captures(Scope::Function(&mut func.clone()));
    }
    let mut params = Vec::new();
    for (name, ty) in &sig.params {
        checker.ensure_by_value(ty, func.span)?;
        let slot = checker.declare_var(name, ty.clone(), func.span)?;
        params.push((name.clone(), slot, ty.clone()));
    }
    if returns {
        checker.ensure_by_value(&sig.return_type, func.span)?;
    }
    let result_slot = (returns && !fref.ensures.is_empty())
        .then(|| checker.alloc_anon_slot("result", sig.return_type.clone()));

    let body = check_block(&mut checker, &func.body)?;
    if returns && !guarantees_return(&body) {
        return Err(CompileError::with_span(
            "E0305",
            &module.display_name,
            &module.source,
            func.span,
            format!(
                "function '{}' returns '{}' but not all paths return a value",
                func.name, sig.return_type
            ),
        )
        .with_hint("add a 'return' statement on all control-flow paths"));
    }

    let is_entry_main = module.id == 0 && func.name == "main";
    Ok(TFunction {
        key: sig.key.clone(),
        name: sig.display_name.clone(),
        sym_name: sig.sym_name.clone(),
        strict: func.strict,
        is_entry_main,
        main_has_args: is_entry_main && params.len() == 2,
        params,
        param_owned: sig.param_owned.clone(),
        result_slot,
        return_type: sig.return_type.clone(),
        requires: fref.requires.clone(),
        ensures: fref.ensures.clone(),
        ..with_body(module, checker, func.span, body)
    })
}

fn check_test(
    module: &LoadedModule,
    tables: &Tables,
    index: usize,
    test: &TestDecl,
) -> Result<TFunction, CompileError> {
    let mut checker = FnChecker::new(module, tables, &mono::test_name(index), Type::Void);
    if tables.generics.closures.holders.contains(&(module.id, mono::test_name(index))) {
        checker.captures = captures(Scope::Body(&mut test.body.clone()));
    }
    let body = check_block(&mut checker, &test.body)?;
    Ok(TFunction {
        key: format!("m{}::__test_{}", module.id, index),
        name: format!("test \"{}\"", test.name),
        sym_name: format!("_{}__test_{}", module.sym_prefix, index),
        is_test: true,
        test_title: Some(test.name.clone()),
        ..with_body(module, checker, test.span, body)
    })
}

fn check_block(checker: &mut FnChecker, block: &Block) -> Result<Vec<TStmt>, CompileError> {
    let body = checker.check_block_stmts(block)?;
    Ok(checker.lift(body))
}

/// A function without a name and parameters.
fn with_body(module: &LoadedModule, checker: FnChecker, span: Span, body: Vec<TStmt>) -> TFunction {
    TFunction {
        key: String::new(),
        name: String::new(),
        sym_name: String::new(),
        file: module.display_name.clone(),
        is_library: module.is_library,
        source: module.source.clone(),
        span,
        strict: false,
        is_entry_main: false,
        main_has_args: false,
        zero_stack: false,
        is_test: false,
        test_title: None,
        params: Vec::new(),
        param_owned: Vec::new(),
        slot_names: checker.slot_names,
        slot_types: checker.slot_types,
        result_slot: None,
        return_type: Type::Void,
        requires: Vec::new(),
        ensures: Vec::new(),
        body,
    }
}

fn guarantees_return(stmts: &[TStmt]) -> bool {
    for stmt in stmts {
        match stmt {
            TStmt::Return { .. } => return true,
            TStmt::Block(inner) | TStmt::Arena { body: inner, .. } => {
                if guarantees_return(inner) {
                    return true;
                }
            }
            // Only a `return` leaves such a loop.
            TStmt::While { cond, body, .. } if matches!(cond.kind, TExprKind::BoolLit(true)) && !breaks(body) => {
                return true;
            }
            TStmt::If {
                then_body,
                else_body: Some(else_stmts),
                ..
            } => {
                if guarantees_return(then_body) && guarantees_return(else_stmts) {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

/// Does a `break` in these statements end the loop around them?
fn breaks(stmts: &[TStmt]) -> bool {
    stmts.iter().any(|stmt| match stmt {
        TStmt::Break { .. } => true,
        TStmt::Block(body) | TStmt::Arena { body, .. } => breaks(body),
        TStmt::If { then_body, else_body, .. } => breaks(then_body) || else_body.as_deref().is_some_and(breaks),
        _ => false,
    })
}
