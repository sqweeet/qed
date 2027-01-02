//! What crosses the border to C. The prover, the ranges of enums, the memory
//! check and the thread check all ask here what C code may write or call.
//!
//! Memory and functions reach C through the arguments of an `extern fn`, also
//! behind `...`, through callbacks and what these return, and through every
//! object that one of them leads to. A pointer that becomes a `ptr` counts too:
//! nobody follows it from there. C gives memory and functions back as results,
//! as arguments of callbacks, and by writing them into memory that it knows.
//!
//! The code of `std` and the C functions it declares are trusted to do only what
//! they say.
use std::collections::{HashMap, HashSet};

use crate::diagnostics::CompileError;
use crate::prover::conversions;
use crate::prover::walk::{each_expr, each_stmt, run_exprs};
use crate::syntax::ast::Type;

use super::closures::is_closure_call;
use super::externs::is_narrow;
use super::ir::{CheckedProgram, StructLayout, TExpr, TExprKind, TFuncRef, TFunction};

type Registry = HashMap<String, TFuncRef>;
type Layouts = HashMap<String, StructLayout>;

/// These functions of C call nothing and keep nothing of their arguments. Only
/// if `std` declares them: a program can link its own function `free`.
const FORGETFUL: &[&str] = &["_free", "_realloc", "_memset", "_memcmp"];
/// The memory they return holds nothing that C has put there.
const ALLOCATORS: &[&str] = &["_malloc", "_calloc", "_realloc"];

#[derive(Default)]
pub(crate) struct Border {
    /// Types of the values that C gets, and whether it may write them as well.
    crossed: HashSet<(Type, bool)>,
    /// The types that the calls of a C function really pass, by its key.
    passed: HashMap<String, HashSet<Type>>,
    /// The memory that a pointer leads to which became one of another type.
    hidden: HashSet<Type>,
    /// C gets an object of `std` whose type does not say what it leads to.
    sealed: bool,
}

impl Border {
    /// Without the C functions and the code of the module `trusted`.
    pub fn new<'a>(
        registry: &Registry,
        layouts: &Layouts,
        functions: impl Iterator<Item = &'a TFunction> + Clone,
        trusted: Option<&str>,
    ) -> Self {
        let mut out = Self::default();
        let counts = |key: &str| trusted.is_none_or(|module| module_of(key) != module);
        let mut work = Vec::new();
        for (_, callee) in registry.iter().filter(|(key, f)| f.is_extern && counts(key)) {
            work.extend(callee.param_types.iter().map(|ty| (ty.clone(), false)));
            work.push((callee.return_type.clone(), true));
        }
        for func in functions.clone().filter(|func| counts(&func.key)) {
            exprs(func, &mut |e| {
                if let TExprKind::Call { callee_key, args, .. } = &e.kind {
                    if registry.get(callee_key).is_some_and(|f| f.is_extern) {
                        let passed = out.passed.entry(callee_key.clone()).or_default();
                        for arg in args.iter().filter(|arg| !passed.contains(&arg.ty)).collect::<Vec<_>>() {
                            passed.insert(arg.ty.clone());
                        }
                    }
                }
            });
        }
        work.extend(out.passed.values().flatten().map(|ty| (ty.clone(), false)));
        let library = library_modules(functions.clone());
        let casts = |func: &TFunction, work: &mut Vec<(Type, bool)>, ways: &mut Vec<Type>| {
            hidden(func, registry, &library, &mut |from, to, _| {
                work.push((from.clone(), false));
                work.push((to.clone(), true));
                ways.push(from.clone());
            });
        };
        let mut ways = Vec::new();
        for func in functions.clone().filter(|func| !func.is_library && counts(&func.key)) {
            casts(func, &mut work, &mut ways);
        }
        out.cross(work, layouts);
        // The type `Mutex<T>` has only a `ptr`. The casts in its module tell what
        // lies there.
        out.sealed = out.crossed.iter().any(|(ty, _)| is_sealed(ty, &library, layouts));
        if out.sealed {
            let mut work = Vec::new();
            for func in functions.filter(|func| func.is_library && counts(&func.key)) {
                casts(func, &mut work, &mut ways);
            }
            out.cross(work, layouts);
        }
        out.hide(ways, layouts);
        out
    }

    fn cross(&mut self, mut work: Vec<(Type, bool)>, layouts: &Layouts) {
        while let Some((ty, written)) = work.pop() {
            if self.crossed.contains(&(ty.clone(), written)) {
                continue;
            }
            match &ty {
                Type::Pointer(inner) | Type::Slice(inner) => work.push(((**inner).clone(), true)),
                Type::Fn { params, ret } => {
                    work.extend(params.iter().map(|ty| (ty.clone(), true)));
                    work.push(((**ret).clone(), written));
                }
                _ => work.extend(inside(&ty, layouts).map(|ty| (ty.clone(), written))),
            }
            self.crossed.insert((ty, written));
        }
    }

    fn hide(&mut self, mut ways: Vec<Type>, layouts: &Layouts) {
        let mut seen = HashSet::new();
        while let Some(ty) = ways.pop() {
            if !seen.insert(ty.clone()) {
                continue;
            }
            match &ty {
                Type::Pointer(inner) | Type::Slice(inner) => {
                    self.hidden.insert((**inner).clone());
                    ways.push((**inner).clone());
                }
                Type::Fn { .. } => {}
                _ => ways.extend(inside(&ty, layouts).cloned()),
            }
        }
    }

    pub fn of_program(program: &CheckedProgram, trusted: Option<&str>) -> Self {
        let functions = program.functions.iter().chain(&program.tests);
        Self::new(&program.func_registry, &program.struct_layouts, functions, trusted)
    }

    /// C may put any bits into memory of these types.
    pub fn written(&self) -> impl Iterator<Item = &Type> {
        self.crossed.iter().filter(|(_, written)| *written).map(|(ty, _)| ty)
    }

    /// What lies behind pointers that C knows only as `ptr`, or under another type.
    pub fn hidden(&self) -> impl Iterator<Item = &Type> {
        self.hidden.iter()
    }

    /// The functions that C may call. For those that it may also make, the flag
    /// is set: a call in QED may run C code then.
    pub fn functions(&self) -> impl Iterator<Item = (&Type, bool)> {
        self.crossed.iter().filter(|(ty, _)| matches!(ty, Type::Fn { .. })).map(|(ty, written)| (ty, *written))
    }

    /// C may call a function of the program during any call of C code.
    pub fn calls_back(&self) -> bool {
        self.functions().next().is_some()
    }

    /// A C function outside of the module `trusted` through which C learns of a
    /// function, if it is a call or a declaration that tells.
    pub fn giver<'p>(&self, program: &'p CheckedProgram, trusted: Option<&str>) -> Option<&'p str> {
        let outside = |key: &str| trusted.is_none_or(|module| module_of(key) != module);
        let gives = |(key, f): &(&'p String, &'p TFuncRef)| {
            let mut border = Self::default();
            let types = f.param_types.iter().chain(self.passed(key)).map(|ty| (ty.clone(), false));
            border.cross(types.chain([(f.return_type.clone(), true)]).collect(), &program.struct_layouts);
            f.is_extern && outside(key) && border.calls_back()
        };
        program.func_registry.iter().filter(gives).map(|(_, f)| f.display_name.as_str()).min()
    }

    /// A value of this function type may be a function that C has put there.
    pub fn may_make(&self, ty: &Type) -> bool {
        self.crossed.contains(&(ty.clone(), true))
    }

    pub fn passed(&self, callee_key: &str) -> impl Iterator<Item = &Type> {
        self.passed.get(callee_key).into_iter().flatten()
    }
}

/// The types of the C functions that a call through a value may run: those of
/// the program's `extern fn`s that are used as values, and those that C makes.
pub(crate) fn foreign_values(program: &CheckedProgram) -> HashSet<Type> {
    let externs: HashSet<&str> =
        program.func_registry.values().filter(|f| f.is_extern).map(|f| f.target_sym.as_str()).collect();
    let border = Border::of_program(program, None);
    let mut out: HashSet<Type> = border.functions().filter(|(_, made)| *made).map(|(ty, _)| ty.clone()).collect();
    for func in program.functions.iter().chain(&program.tests) {
        exprs(func, &mut |e| match &e.kind {
            TExprKind::FuncRef { target_sym } if externs.contains(target_sym.as_str()) => drop(out.insert(e.ty.clone())),
            _ => {}
        });
    }
    out
}

/// C calls a function that lies in memory without the adapter that clears the
/// upper bits of `i32`, `bool` and other narrow parameters, see
/// `backend/adapters.rs`: nobody sees which function it is.
pub(crate) fn check(program: &CheckedProgram) -> Result<(), CompileError> {
    let (registry, layouts) = (&program.func_registry, &program.struct_layouts);
    let library = library_modules(program.functions.iter().chain(&program.tests));
    let mut good = HashSet::new();
    let mut stored = |ty: &Type| {
        let found = if good.contains(ty) { None } else { stored_function(ty, layouts) };
        if found.is_none() {
            good.insert(ty.clone());
        }
        found
    };
    for func in program.functions.iter().chain(&program.tests).filter(|func| !func.is_library) {
        let mut problem = None;
        exprs(func, &mut |e| {
            let found = match &e.kind {
                TExprKind::Call { callee_key, args, .. } => {
                    let Some(callee) = registry.get(callee_key).filter(|f| f.is_extern) else { return };
                    let declared = callee.param_types.iter().chain([&callee.return_type]);
                    declared.chain(args.iter().map(|arg| &arg.ty)).find_map(&mut stored)
                }
                TExprKind::FuncRef { target_sym } if matches!(e.ty, Type::Fn { .. }) => {
                    if registry.values().any(|f| f.is_extern && f.target_sym == *target_sym) { stored(&e.ty) } else { None }
                }
                _ => None,
            };
            if let Some(found) = found {
                problem.get_or_insert((e.span, found));
            }
        });
        hidden(func, registry, &library, &mut |from, to, value| {
            let found = Some(from).filter(|ty| has_narrow_params(ty, layouts)).cloned().or_else(|| stored(from)).or_else(|| stored(to));
            if let Some(found) = found {
                problem.get_or_insert((value.span, found));
            }
        });
        if let Some((span, ty)) = problem {
            let message = format!("C code can get memory that holds a '{ty}', and it cannot call it correctly");
            return Err(CompileError::with_span("E0301", &func.file, &func.source, span, message).with_hint(
                "C leaves the upper bits of narrow numbers, bool and enums undefined: use `int` or `ptr` for the \
                 parameters of the function in the object, or pass the function by its name as an argument",
            ));
        }
    }
    Ok(())
}

fn is_sealed(ty: &Type, library: &HashSet<&str>, layouts: &Layouts) -> bool {
    matches!(ty, Type::Struct(Some(module), _) if library.contains(module.as_str()))
        && inside(ty, layouts).any(|field| *field == Type::Ptr)
}

fn has_narrow_params(ty: &Type, layouts: &Layouts) -> bool {
    matches!(ty, Type::Fn { params, .. } if params.iter().any(|ty| is_narrow(ty, layouts)))
}

/// A function with narrow parameters in memory that this value leads to. The
/// value itself may be one.
fn stored_function(ty: &Type, layouts: &Layouts) -> Option<Type> {
    let mut seen = HashSet::new();
    let mut work = vec![(ty.clone(), false)];
    while let Some((ty, in_memory)) = work.pop() {
        if !seen.insert((ty.clone(), in_memory)) {
            continue;
        }
        match &ty {
            Type::Pointer(inner) | Type::Slice(inner) => work.push(((**inner).clone(), true)),
            Type::Fn { .. } if in_memory && has_narrow_params(&ty, layouts) => return Some(ty),
            Type::Fn { params, ret } => work.extend(params.iter().chain([&**ret]).map(|ty| (ty.clone(), false))),
            _ => work.extend(inside(&ty, layouts).map(|ty| (ty.clone(), true))),
        }
    }
    None
}

fn module_of(key: &str) -> &str {
    key.split("::").next().unwrap_or(key)
}

/// The modules of `std` that the program uses. A closure that only `std` calls
/// is marked as well, but the program has written it.
fn library_modules<'a>(functions: impl Iterator<Item = &'a TFunction>) -> HashSet<&'a str> {
    functions.filter(|func| func.is_library && !is_closure_call(&func.key)).map(|func| module_of(&func.key)).collect()
}

fn exprs<'a>(func: &'a TFunction, f: &mut dyn FnMut(&'a TExpr)) {
    func.requires.iter().chain(&func.ensures).for_each(|contract| each_expr(&contract.expr, f));
    each_stmt(&func.body, &mut |stmt| run_exprs(stmt, &mut |e| each_expr(e, f)));
}

/// Calls `f` where a pointer becomes one of another type, so that C may get it
/// or may have made it without a trace in the types.
fn hidden(
    func: &TFunction, registry: &Registry, library: &HashSet<&str>, f: &mut dyn FnMut(&Type, &Type, &TExpr),
) {
    let calls = |e: &TExpr, names: &[&str]| {
        matches!(&e.kind, TExprKind::Call { callee_key, .. }
            if library.contains(module_of(callee_key)) && registry.get(callee_key).is_some_and(|f| f.is_extern && names.contains(&f.target_sym.as_str())))
    };
    let mut harmless: HashSet<*const TExpr> = HashSet::new();
    exprs(func, &mut |e| match &e.kind {
        TExprKind::Call { args, .. } if calls(e, FORGETFUL) => harmless.extend(args.iter().map(std::ptr::from_ref)),
        TExprKind::Cast { expr, .. } if calls(expr, ALLOCATORS) => drop(harmless.insert(e)),
        _ => {}
    });
    let bytes = |ty: &Type| matches!(ty, Type::Str | Type::Ptr) || matches!(ty, Type::Pointer(e) if **e == Type::U8);
    let is_function = |ty: &Type| matches!(ty, Type::Fn { .. });
    let is_pointer = |ty: &Type| matches!(ty, Type::Str | Type::Ptr | Type::Pointer(_)) || is_function(ty);
    conversions(std::iter::once(func), registry, &mut |from, to, value| {
        let changes = from != to && is_pointer(from) && is_pointer(to) && !(bytes(from) && bytes(to)) && !(is_function(from) && is_function(to));
        if changes && !harmless.contains(&std::ptr::from_ref(value)) {
            f(from, to, value);
        }
    });
}

/// The fields of a struct or the payloads of an enum.
fn inside<'a>(ty: &Type, layouts: &'a Layouts) -> impl Iterator<Item = &'a Type> {
    let layout = match ty {
        Type::Struct(Some(module), name) => layouts.get(&format!("{module}::{name}")),
        Type::Enum(key, _) => layouts.get(key),
        _ => None,
    };
    layout.into_iter().flat_map(|l| {
        l.fields.iter().map(|(_, ty, _)| ty).chain(l.enum_variants.iter().filter_map(|(_, payload)| payload.as_ref()))
    })
}
