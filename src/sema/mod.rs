pub(crate) mod checker;
pub(crate) mod collect;
pub mod effects;
pub(crate) mod externs;
pub mod ir;
pub(crate) mod mono;
pub(crate) mod types;
pub mod visit;

use std::collections::HashMap;

use crate::diagnostics::{CompileError, Span};
use crate::syntax::ast::Type;
use crate::syntax::loader::Program;

use self::checker::FnChecker;
use self::collect::{
    build_func_registry, build_struct_layouts, collect_consts, collect_enums,
    collect_function_sigs, collect_struct_names,
};
use self::ir::*;

#[derive(Debug, Clone)]
pub(crate) struct FuncSig {
    pub key: String,
    pub sym_name: String,
    pub display_name: String,
    pub params: Vec<(String, Type)>,
    pub param_owned: Vec<bool>,
    pub return_type: Type,
    pub ret_is_i32: bool,
    pub is_extern: bool,
    pub variadic: bool,
    pub has_contracts: bool,
    pub param_inferred_consumed: Vec<bool>,
}

pub fn check_program(program: &Program, require_main: bool) -> Result<CheckedProgram, CompileError> {
    validate_selective_imports(program)?;
    let mut program = program.clone();
    mono::monomorphize_and_lower_impls(&mut program)?;
    let struct_exists = collect_struct_names(&program)?;
    let enums = collect_enums(&program, &struct_exists)?;
    let consts = collect_consts(&program, &struct_exists, &enums)?;
    let struct_layouts = build_struct_layouts(&program, &struct_exists, &enums)?;
    let sigs = collect_function_sigs(&program, &struct_exists, &enums)?;

    if require_main && !sigs[0].contains_key("main") {
        return Err(CompileError::new(
            "E0304",
            &program.modules[0].display_name,
            "entry file must define a 'main' function (e.g. `fn main() -> int { return 0; }`)",
        )
        .with_hint("add `fn main() -> int { return 0; }` or run `qedc test` for test-only files"));
    }

    let func_registry = build_func_registry(
        &program,
        &sigs,
        &struct_exists,
        &struct_layouts,
        &enums,
        &consts,
    )?;
    let (functions, tests) = check_all_bodies(
        &program,
        &sigs,
        &struct_exists,
        &struct_layouts,
        &enums,
        &consts,
        &func_registry,
    )?;

    let enum_tags = enums
        .values()
        .filter(|def| !def.is_data)
        .map(|def| {
            let mut tags: Vec<i64> = def.variants.iter().map(|(_, tag)| *tag).collect();
            tags.sort_unstable();
            (def.canonical_key.clone(), tags)
        })
        .collect();
    Ok(CheckedProgram {
        functions,
        tests,
        struct_layouts,
        func_registry,
        enum_tags,
        uses_std_net: program.uses_std_net,
    })
}

#[allow(clippy::too_many_arguments)]
fn check_all_bodies(
    program: &Program,
    sigs: &[HashMap<String, FuncSig>],
    struct_exists: &HashMap<(usize, String), Span>,
    struct_layouts: &HashMap<String, StructLayout>,
    enums: &HashMap<(usize, String), EnumDef>,
    consts: &HashMap<(usize, String), ConstVal>,
    func_registry: &HashMap<String, TFuncRef>,
) -> Result<(Vec<TFunction>, Vec<TFunction>), CompileError> {
    let mut typed_functions = Vec::new();
    let mut typed_tests = Vec::new();

    for module in &program.modules {
        for func in &module.ast.functions {
            let sig = &sigs[module.id][&func.name];
            let fref = &func_registry[&sig.key];

            let mut checker = FnChecker::new(
                module,
                sigs,
                struct_exists,
                struct_layouts,
                enums,
                consts,
                sig.return_type.clone(),
            );
            let mut params = Vec::new();
            for (pname, pty) in &sig.params {
                checker.ensure_value_copyable(pty, func.span)?;
                let slot = checker.declare_var(pname, pty.clone(), func.span)?;
                params.push((pname.clone(), slot, pty.clone()));
            }
            if sig.return_type != Type::Void {
                checker.ensure_value_copyable(&sig.return_type, func.span)?;
            }
            let result_slot = if !fref.ensures.is_empty() && sig.return_type != Type::Void {
                Some(checker.alloc_anon_slot("result", sig.return_type.clone()))
            } else {
                None
            };

            let body = checker.check_block_stmts(&func.body)?;
            let body = checker.lift(body);
            if sig.return_type != Type::Void && !guarantees_return(&body) {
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
            typed_functions.push(TFunction {
                key: sig.key.clone(),
                name: sig.display_name.clone(),
                sym_name: sig.sym_name.clone(),
                file: module.display_name.clone(),
                source: module.source.clone(),
                span: func.span,
                is_entry_main,
                main_has_args: is_entry_main && params.len() == 2,
                zero_stack: false,
                is_test: false,
                test_title: None,
                params,
                param_owned: sig.param_owned.clone(),
                slot_names: checker.slot_names,
                slot_types: checker.slot_types,
                result_slot,
                return_type: sig.return_type.clone(),
                requires: fref.requires.clone(),
                ensures: fref.ensures.clone(),
                body,
            });
        }

        for (t_idx, td) in module.ast.tests.iter().enumerate() {
            let mut checker = FnChecker::new(
                module,
                sigs,
                struct_exists,
                struct_layouts,
                enums,
                consts,
                Type::Void,
            );
            let body = checker.check_block_stmts(&td.body)?;
            let body = checker.lift(body);
            typed_tests.push(TFunction {
                key: format!("m{}::__test_{}", module.id, t_idx),
                name: format!("test \"{}\"", td.name),
                sym_name: format!("_{}__test_{}", module.sym_prefix, t_idx),
                file: module.display_name.clone(),
                source: module.source.clone(),
                span: td.span,
                is_entry_main: false,
                main_has_args: false,
                zero_stack: false,
                is_test: true,
                test_title: Some(td.name.clone()),
                params: Vec::new(),
                param_owned: Vec::new(),
                slot_names: checker.slot_names,
                slot_types: checker.slot_types,
                result_slot: None,
                return_type: Type::Void,
                requires: Vec::new(),
                ensures: Vec::new(),
                body,
            });
        }
    }

    Ok((typed_functions, typed_tests))
}

fn validate_selective_imports(program: &Program) -> Result<(), CompileError> {
    use std::collections::HashSet;
    let exports_by_mod: Vec<HashSet<&str>> = program
        .modules
        .iter()
        .map(|m| {
            let mut set = HashSet::new();
            for c in &m.ast.consts {
                set.insert(c.name.as_str());
            }
            for e in &m.ast.enums {
                set.insert(e.name.as_str());
            }
            for s in &m.ast.structs {
                set.insert(s.name.as_str());
            }
            for ext in &m.ast.externs {
                set.insert(ext.name.as_str());
            }
            for f in &m.ast.functions {
                set.insert(f.name.as_str());
            }
            set
        })
        .collect();

    for module in &program.modules {
        for (sym_name, &(target_mod, span)) in &module.imported_symbols {
            if !exports_by_mod[target_mod].contains(sym_name.as_str()) {
                return Err(CompileError::with_span(
                    "E0253",
                    &module.display_name,
                    &module.source,
                    span,
                    format!(
                        "module '{}' has no symbol '{}'",
                        program.modules[target_mod].display_name, sym_name
                    ),
                )
                .with_hint(
                    "check the spelling of the imported function, const, struct, or enum name",
                ));
            }
        }
    }
    Ok(())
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
