//! Which functions use the variables of modules, directly or through calls.
//!
//! These variables are the only memory that functions share without passing it.
//! `Uses::of_program` answers for every function: which ones may it read, and
//! which ones may it change?
use std::collections::{BTreeMap, HashMap, HashSet};

use crate::prover::walk::{each_stmt, parts, run_exprs};
use crate::syntax::ast::Type;

use super::ir::{CheckedProgram, StructLayout, TExpr, TExprKind, TFunction, TStmt};

/// A variable of a module: a field of the static object `sym`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Place {
    pub sym: String,
    pub offset: usize,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Access {
    pub reads: bool,
    /// True as well when a variable that can hold memory is only read: its
    /// value leads to objects, and the function may change those.
    pub writes: bool,
}

pub type Used = BTreeMap<Place, Access>;

/// Contracts count, although the prover removes the checks that it proves.
pub struct Uses {
    functions: HashMap<String, Used>,
}

impl Uses {
    /// Must see the program before the memory pass lowers it.
    pub fn of_program(program: &CheckedProgram) -> Self {
        let statics: HashSet<&str> =
            program.statics.iter().filter(|data| data.elem.is_none()).map(|data| data.sym.as_str()).collect();
        let by_symbol: HashMap<&str, &str> =
            program.functions.iter().map(|f| (f.sym_name.as_str(), f.key.as_str())).collect();
        let all = || program.functions.iter().chain(&program.tests);
        let mut direct: Vec<(&str, Direct)> = all().map(|f| (f.key.as_str(), Direct::of(f, &statics, program))).collect();

        // Any function whose address is taken may run in an indirect call, and
        // in a C function once C knows a callback.
        let taken: Vec<&str> =
            direct.iter().flat_map(|(_, d)| &d.taken).filter_map(|sym| by_symbol.get(sym).copied()).collect();
        // `std/thread` runs only what the program gives to it, and nothing of
        // that may use a variable (`E0421`, see `threads/variables.rs`).
        let threads = thread_module(program);
        let is_threads = |key: &str| key.split_once("::").is_some_and(|(module, _)| Some(module) == threads);
        let is_extern = |key: &&str| !is_threads(key) && program.func_registry.get(*key).is_some_and(|f| f.is_extern);
        let has_callbacks = calls_back(program).is_some();
        for (_, function) in direct.iter_mut().filter(|(key, _)| !is_threads(key)) {
            if function.calls_unknown || has_callbacks && function.calls.iter().any(is_extern) {
                function.calls.extend(&taken);
            }
        }

        let mut functions: HashMap<String, Used> = HashMap::new();
        loop {
            let mut changed = false;
            for (key, function) in &direct {
                let mut used = function.used.clone();
                for callee in &function.calls {
                    for (place, access) in functions.get(*callee).into_iter().flatten() {
                        add(&mut used, place.clone(), *access);
                    }
                }
                if functions.get(*key) != Some(&used) {
                    functions.insert(key.to_string(), used);
                    changed = true;
                }
            }
            if !changed {
                return Self { functions };
            }
        }
    }

    /// What the function with this key uses, see `TFunction::key`.
    pub fn of(&self, key: &str) -> &Used {
        static NOTHING: Used = Used::new();
        self.functions.get(key).unwrap_or(&NOTHING)
    }
}

/// A C function that may call functions of the program, except for those of
/// `std/thread`.
pub fn calls_back(program: &CheckedProgram) -> Option<&str> {
    let threads = thread_module(program);
    let outside = |key: &str| key.split_once("::").map(|(module, _)| module) != threads;
    let mut found: Vec<&str> = program.func_registry.iter().filter(|(key, f)| f.is_extern && outside(key)).filter(|(_, f)| {
        f.param_types.iter().chain([&f.return_type]).any(|ty| holds_function(ty, &program.struct_layouts))
    }).map(|(_, f)| f.display_name.as_str()).collect();
    found.sort_unstable();
    found.first().copied()
}

/// The module `std/thread`, if the program uses it: `m3`.
pub fn thread_module(program: &CheckedProgram) -> Option<&str> {
    program.struct_layouts.iter().find(|(key, l)| l.release.is_some() && key.ends_with("::AtomicInt")).and_then(|(key, _)| Some(key.split_once("::")?.0))
}

fn add(used: &mut Used, place: Place, access: Access) {
    let entry = used.entry(place).or_default();
    entry.reads |= access.reads;
    entry.writes |= access.writes;
}

/// Can C reach a function through a value of this type?
fn holds_function(ty: &Type, layouts: &HashMap<String, StructLayout>) -> bool {
    let mut work = vec![ty];
    let mut seen = HashSet::new();
    while let Some(ty) = work.pop() {
        let key = match ty {
            Type::Fn { .. } => return true,
            Type::Pointer(inner) | Type::Slice(inner) => {
                work.push(inner);
                continue;
            }
            Type::Struct(Some(module), name) => format!("{module}::{name}"),
            Type::Enum(key, _) => key.clone(),
            _ => continue,
        };
        let Some(layout) = layouts.get(&key).filter(|_| seen.insert(key)) else { continue };
        work.extend(layout.fields.iter().map(|(_, ty, _)| ty));
        work.extend(layout.enum_variants.iter().filter_map(|(_, payload)| payload.as_ref()));
    }
    false
}

/// What a function does itself.
#[derive(Default)]
struct Direct<'a> {
    used: Used,
    calls: HashSet<&'a str>,
    /// Symbols whose address it takes.
    taken: HashSet<&'a str>,
    calls_unknown: bool,
}

impl<'a> Direct<'a> {
    fn of(function: &'a TFunction, statics: &HashSet<&str>, program: &CheckedProgram) -> Self {
        let mut out = Self::default();
        each_stmt(&function.body, &mut |stmt| {
            let mut store = None;
            if let TStmt::StoreField { base, offset, .. } = stmt {
                if let Some(sym) = variables(base, statics) {
                    let place = Place { sym: sym.to_string(), offset: *offset };
                    add(&mut out.used, place, Access { reads: false, writes: true });
                    store = Some(base);
                }
            }
            run_exprs(stmt, &mut |expr| {
                if !store.is_some_and(|base| std::ptr::eq(base, expr)) {
                    out.visit(expr, statics, program);
                }
            });
        });
        // Checks at the start run in the caller, who also uses this function.
        for contract in function.requires.iter().chain(&function.ensures) {
            out.visit(&contract.expr, statics, program);
        }
        out
    }

    fn visit(&mut self, expr: &'a TExpr, statics: &HashSet<&str>, program: &CheckedProgram) {
        match &expr.kind {
            TExprKind::FieldLoad { base, offset, field_ty } => {
                if let Some(sym) = variables(base, statics) {
                    let is_number = field_ty.is_numeric()
                        || matches!(field_ty, Type::Bool | Type::Fn { .. })
                        || matches!(field_ty, Type::Enum(..)) && !field_ty.is_data_enum_with(&program.struct_layouts);
                    let place = Place { sym: sym.to_string(), offset: *offset };
                    add(&mut self.used, place, Access { reads: true, writes: !is_number });
                    return;
                }
            }
            TExprKind::FuncRef { target_sym } => drop(self.taken.insert(target_sym)),
            TExprKind::Call { callee_key, .. } => drop(self.calls.insert(callee_key)),
            TExprKind::CallIndirect { .. } if expr.taken_place().is_none() => self.calls_unknown = true,
            _ => {}
        }
        parts(expr, &mut |e| self.visit(e, statics, program));
    }
}

/// The static object whose address this is.
fn variables<'a>(base: &'a TExpr, statics: &HashSet<&str>) -> Option<&'a str> {
    match &base.kind {
        TExprKind::FuncRef { target_sym } if statics.contains(target_sym.as_str()) => Some(target_sym),
        _ => None,
    }
}
