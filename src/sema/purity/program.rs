//! What the analysis asks about the whole program.
use std::collections::{HashMap, HashSet};

use crate::prover::walk::{each_expr, each_stmt, nested, own_exprs, run_exprs};
use crate::sema::border::Border;
use crate::sema::ir::{CheckedProgram, TExpr, TExprKind, TFunction, TStmt};
use crate::syntax::ast::Type;
use crate::syntax::loader::Program;

use super::foreign::{known, Foreign};
use super::stmt::is_panic;

pub(super) struct Index<'a> {
    pub checked: &'a CheckedProgram,
    pub functions: HashMap<&'a str, &'a TFunction>,
    pub by_symbol: HashMap<&'a str, &'a str>,
    /// Functions that a value may hold, and their types.
    taken: Vec<(&'a str, Type)>,
    /// Values of these types may be functions that no part of the program names.
    pub unknown: HashSet<Type>,
    /// The functions that can do nothing a contract may not.
    quiet: HashSet<&'a str>,
    /// The modules of `std`, as keys begin.
    library: HashSet<String>,
    /// The symbols in C that the program itself declares as something that may
    /// do everything. Another declaration of its own does not change that.
    untrusted: HashSet<&'a str>,
}

impl<'a> Index<'a> {
    pub fn new(program: &Program, checked: &'a CheckedProgram) -> Self {
        let library = program.modules.iter().filter(|m| m.is_library).map(|m| format!("m{}", m.id)).collect();
        let all = || checked.functions.iter().chain(&checked.tests);
        let functions: HashMap<&str, &TFunction> = all().map(|f| (f.key.as_str(), f)).collect();
        let mut by_symbol: HashMap<&str, &str> = all().map(|f| (f.sym_name.as_str(), f.key.as_str())).collect();
        let foreign = || checked.func_registry.iter().filter(|(_, f)| f.is_extern);
        let own = foreign().filter(|(key, _)| !in_library(&library, key));
        let untrusted: HashSet<&str> =
            own.filter(|(_, f)| matches!(known(f, false), Foreign::Unknown)).map(|(_, f)| f.target_sym.as_str()).collect();
        // A value knows only the symbol: the worst declaration counts.
        let mut keys: Vec<_> = foreign().map(|(key, f)| (in_library(&library, key), key.as_str(), f)).collect();
        keys.sort_by_key(|(in_std, key, f)| (*in_std, !matches!(known(f, *in_std), Foreign::Unknown), *key));
        for (_, key, f) in keys {
            by_symbol.entry(&f.target_sym).or_insert(key);
        }
        let mut taken: HashMap<&str, Type> = HashMap::new();
        let mut note = |expr: &'a TExpr| {
            if let (TExprKind::FuncRef { target_sym }, Type::Fn { .. }) = (&expr.kind, &expr.ty) {
                taken.insert(target_sym, expr.ty.clone());
            }
        };
        for f in all() {
            each_stmt(&f.body, &mut |stmt| {
                run_exprs(stmt, &mut |e| each_expr(e, &mut note));
            });
            for contract in f.requires.iter().chain(&f.ensures) {
                each_expr(&contract.expr, &mut note);
            }
        }
        let border = Border::of_program(checked, None);
        let unknown = border.functions().filter(|(_, made)| *made).map(|(ty, _)| ty.clone()).collect();
        let mut index =
            Self { checked, functions, by_symbol, taken: taken.into_iter().collect(), unknown, quiet: HashSet::new(), library, untrusted };
        let quiet = foreign().map(|(key, _)| key.as_str());
        let quiet = quiet.filter(|key| matches!(index.foreign(key), Foreign::Reads | Foreign::Finds));
        index.quiet = quiet_functions(&index.functions, quiet);
        index
    }

    /// The functions a value of this type may be.
    pub fn taken_functions<'b>(&'b self, ty: &'b Type) -> impl Iterator<Item = &'a str> + 'b {
        self.taken.iter().filter(move |(_, of)| of == ty).map(|(sym, _)| *sym)
    }

    /// Without the types of an unknown function every struct is a place.
    pub fn param_types(&self, key: &str) -> &'a [Type] {
        self.checked.func_registry.get(key).map_or(&[], |f| &f.param_types)
    }

    pub fn is_quiet(&self, expr: &TExpr) -> bool {
        is_quiet_expr(expr, &self.functions, &|key| self.quiet.contains(key))
    }

    pub fn is_quiet_function(&self, key: &str) -> bool {
        self.quiet.contains(key)
    }

    pub fn foreign(&self, key: &str) -> Foreign {
        let Some(function) = self.checked.func_registry.get(key) else { return Foreign::Unknown };
        let in_std = in_library(&self.library, key);
        if !in_std && self.untrusted.contains(function.target_sym.as_str()) {
            return Foreign::Unknown;
        }
        known(function, in_std)
    }

    pub fn foreign_name<'b>(&'b self, key: &str, sym: &'b str) -> &'b str {
        self.checked.func_registry.get(key).map_or(sym, |f| f.display_name.as_str())
    }
}

pub(super) fn in_library(library: &HashSet<String>, key: &str) -> bool {
    key.split_once("::").is_some_and(|(module, _)| library.contains(module))
}

/// Starts with all functions and the quiet ones of C, and leaves out what is
/// not quiet itself or calls something that is not.
fn quiet_functions<'a>(
    functions: &HashMap<&'a str, &'a TFunction>,
    foreign: impl Iterator<Item = &'a str>,
) -> HashSet<&'a str> {
    let mut quiet: HashSet<&str> = functions.keys().copied().chain(foreign).collect();
    loop {
        let loud: Vec<&str> = quiet
            .iter()
            .filter(|key| {
                let quiet = |key: &str| quiet.contains(key);
                functions.get(*key).is_some_and(|f| !f.body.iter().all(|s| is_quiet_stmt(s, functions, &quiet)))
            })
            .copied()
            .collect();
        if loud.is_empty() {
            return quiet;
        }
        quiet.retain(|key| !loud.contains(key));
    }
}

fn is_quiet_stmt(stmt: &TStmt, functions: &HashMap<&str, &TFunction>, quiet: &dyn Fn(&str) -> bool) -> bool {
    match stmt {
        TStmt::StoreField { .. } | TStmt::StoreIndex { .. } => return false,
        TStmt::Prove { .. } => return true,
        TStmt::Block(body) if is_panic(body) => return true,
        _ => {}
    }
    let mut is = true;
    own_exprs(stmt, &mut |e| is = is && is_quiet_expr(e, functions, quiet));
    nested(stmt, &mut |s| is = is && is_quiet_stmt(s, functions, quiet));
    is
}

fn is_quiet_expr(expr: &TExpr, functions: &HashMap<&str, &TFunction>, quiet: &dyn Fn(&str) -> bool) -> bool {
    let mut is = true;
    each_expr(expr, &mut |e| {
        is &= match &e.kind {
            TExprKind::BuiltinPrint { .. }
            | TExprKind::BuiltinFree { .. }
            | TExprKind::CallIndirect { .. }
            | TExprKind::NewStruct { .. }
            | TExprKind::ArrayLit { .. } => false,
            TExprKind::Call { callee_key, .. } => {
                let takes = functions.get(callee_key.as_str()).is_some_and(|f| f.param_owned.contains(&true));
                quiet(callee_key) && !takes
            }
            _ => true,
        };
    });
    is
}
