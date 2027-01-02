mod bodies;
pub(crate) mod border;
mod buffers;
pub(crate) mod checker;
pub(crate) mod closures;
pub(crate) mod collect;
pub mod effects;
pub(crate) mod externs;
mod defaults;
pub mod global_use;
mod globals;
mod infer;
mod interface;
pub mod ir;
pub(crate) mod mono;
pub mod names;
mod no_value;
mod purity;
pub(crate) mod types;
pub(crate) mod unsigned;
pub mod visit;


use std::cell::OnceCell;
use std::collections::BTreeSet;

use crate::diagnostics::CompileError;
use crate::syntax::ast::Type;
use crate::syntax::loader::{with_library, Library, Program};

use self::bodies::check_all_bodies;
use self::checker::Tables;
use self::collect::{
    build_func_registry, build_struct_layouts, collect_consts, collect_enums,
    collect_function_sigs, collect_struct_names, Constants,
};
use self::defaults::check_defaults;
use self::ir::*;
use self::mono::Monomorphizer;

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
    /// The values of the last parameters, which a call may leave out.
    pub defaults: OnceCell<Vec<TExpr>>,
    /// The last parameter is the place of the call, which only the compiler
    /// gives: `std/thread` keeps the text, so it must never end.
    pub has_place: bool,
}

pub fn check_program(program: &Program, require_main: bool) -> Result<CheckedProgram, CompileError> {
    let mut wanted = BTreeSet::new();
    let mut checked = check_modules(program, require_main, &mut wanted);
    let mut larger = None;
    // A module shows its next method call only when the last one is known.
    while !wanted.is_empty() {
        let Some(program) = with_library(larger.as_ref().unwrap_or(program), &wanted)? else { break };
        wanted.clear();
        checked = check_modules(&program, require_main, &mut wanted);
        larger = Some(program);
    }
    checked
}

/// `wanted` gets the modules whose methods were called without an import.
fn check_modules(
    program: &Program,
    require_main: bool,
    wanted: &mut BTreeSet<Library>,
) -> Result<CheckedProgram, CompileError> {
    validate_selective_imports(program)?;
    let mut program = program.clone();
    globals::add_start(&mut program);
    let mut mono = Monomorphizer::expand(&mut program)?;
    let checked = loop {
        let checked = check_expanded(&program, &mono, require_main);
        match mono.expand_inferred(&mut program) {
            Ok(true) => {}
            Ok(false) => break checked,
            Err(error) => break Err(error),
        }
    };
    wanted.append(&mut mono.generics.wanted_library.borrow_mut());
    let names = mono.names.with_types(&program);
    match checked {
        Ok(checked) => Ok(CheckedProgram { names, ..checked }),
        Err(error) => Err(names.fix(error)),
    }
}

fn check_expanded(
    program: &Program,
    mono: &Monomorphizer,
    require_main: bool,
) -> Result<CheckedProgram, CompileError> {
    let struct_exists = collect_struct_names(program)?;
    let enums = collect_enums(program, &struct_exists)?;
    let mut struct_layouts = build_struct_layouts(program, &struct_exists, &enums)?;
    let Constants { values: consts, statics, layouts } =
        collect_consts(program, &struct_exists, &enums, &struct_layouts)?;
    struct_layouts.extend(layouts.into_iter().map(|layout| (layout.canonical_key.clone(), layout)));
    let sigs = collect_function_sigs(program, &struct_exists, &enums, &mono.names)?;

    if require_main && !sigs[0].contains_key("main") {
        return Err(CompileError::new(
            "E0304",
            &program.modules[0].display_name,
            "entry file must define a 'main' function (e.g. `fn main() -> int { return 0; }`)",
        )
        .with_hint("add `fn main() -> int { return 0; }` or run `qedc test` for test-only files"));
    }

    let tables = Tables {
        sigs: &sigs,
        struct_exists: &struct_exists,
        struct_layouts: &struct_layouts,
        enums: &enums,
        consts: &consts,
        generics: &mono.generics,
    };
    check_defaults(program, &tables)?;
    let func_registry = build_func_registry(program, &tables)?;
    let (functions, tests) = check_all_bodies(program, &tables, &func_registry)?;

    let enum_tags = enums
        .values()
        .filter(|def| !def.is_data)
        .map(|def| {
            let mut tags: Vec<i64> = def.variants.iter().map(|(_, tag)| *tag).collect();
            tags.sort_unstable();
            (def.canonical_key.clone(), tags)
        })
        .collect();
    let mut checked = CheckedProgram {
        functions,
        tests,
        struct_layouts,
        func_registry,
        enum_tags,
        statics,
        uses_std_net: program.uses_std_net,
        has_own_c: program.native.foreign,
        raw_arrays: Default::default(),
        callbacks: Default::default(),
        names: Default::default(),
    };
    globals::check_order(program, &consts, &checked)?;
    buffers::find(program, &mut checked)?;
    purity::check(program, &checked)?;
    Ok(checked)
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
            for i in &m.ast.interfaces {
                set.insert(i.name.as_str());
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
        let mut imported: Vec<_> = module.imported_symbols.iter().collect();
        // The first mistake in the text, not in the map.
        imported.sort_by_key(|(_, (_, span))| span.start);
        for (sym_name, &(target_mod, span)) in imported {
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
