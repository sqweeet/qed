//! Closures: function values that use variables from around them.
//!
//! `closure(int) -> int` is an enum in the entry module, written here. Its
//! variants are the functions that become such a value anywhere in the
//! program: a closure holds a pointer to a struct with its captures, a named
//! function holds nothing. `__qed_call_<type>` looks at the variant and calls the
//! function. So the memory analyzer, the prover and the backends see enums,
//! structs and direct calls.
//!
//! The checker knows the types of the captures and asks for the rest here,
//! see `checker/closure.rs`. The program is checked again with the answer.
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet};

use crate::diagnostics::{CompileError, Span};
use crate::syntax::ast::*;
use crate::syntax::captures::Scope;
use crate::syntax::loader::Program;
use crate::syntax::scopes::Walker;

mod build;
mod rewrite;

use build::{block, define, field, in_module, new_struct, struct_decl, var, variant};
use rewrite::{Boxer, Fixed, Inside, Settle, Take};

use super::infer::{to_source, Place};
use super::mono::{mangle_type, test_name, Monomorphizer};

/// The struct with the captures of one closure.
pub(crate) const ENV: &str = "__qed_Env_";
/// A variable that a closure and the code around it both change.
const CELL: &str = "__qed_Cell_";
pub(crate) const CLOSURE: &str = "__qed_Closure_";
pub(super) const CALL: &str = "__qed_call_";
/// What a moved closure leaves behind. Its payload means nothing: with it the
/// type is an enum with payloads even before the first closure is made.
const EMPTY: &str = "Empty";
const POINTER: &str = "Pointer";

#[derive(Default)]
pub(crate) struct Closures {
    /// By the name of the enum.
    pub types: BTreeMap<String, ClosureType>,
    /// The functions that still have function values in them.
    pub holders: HashSet<(usize, String)>,
    pub made: RefCell<Vec<Closure>>,
    pub cells: RefCell<BTreeMap<Variable, Type>>,
    pub sources: RefCell<Vec<(String, Source)>>,
    /// `let f = fn() { ... };` where `f` never gets another value, by the
    /// place of the function: calls of `f` need not look at the variant.
    pub fixed: HashMap<Place, String>,
    /// The same for the captures of another closure: its struct is made at one
    /// place, so such a field always holds this one function.
    pub captured: HashMap<Capture, String>,
    pub found: RefCell<BTreeMap<Capture, String>>,
    /// The structs of `CELL` by the type of the variable.
    known_cells: HashSet<String>,
}

/// A field of the struct with the captures of a closure.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct Capture {
    pub module: usize,
    pub env: String,
    pub field: String,
}

pub(crate) struct ClosureType {
    pub params: Vec<Type>,
    pub ret: Type,
    pub variants: Vec<Source>,
    is_written: bool,
}

/// What a value of a closure type is made from.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Source {
    Empty,
    /// A function whose name is not known here.
    Pointer,
    Function { module: usize, name: String },
    Closure { module: usize, name: String, env: String },
}

impl Source {
    pub fn variant(&self) -> String {
        match self {
            Source::Empty => EMPTY.to_string(),
            Source::Pointer => POINTER.to_string(),
            Source::Function { module, name } | Source::Closure { module, name, .. } => format!("m{module}_{name}"),
        }
    }
}

/// A variable of a function by its place in the text.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct Variable {
    pub module: usize,
    pub function: String,
    pub name: String,
    pub start: usize,
}

/// A function value with everything that the checker found out about it.
pub(crate) struct Closure {
    pub place: Place,
    pub span: Span,
    pub captures: Vec<Field>,
    /// `let f = fn() { f(); };`: the name that stands for the function itself.
    pub own_name: Option<String>,
}

pub(crate) struct Field {
    pub name: String,
    pub ty: Type,
    pub is_owned: bool,
    /// The function changes it, so it stays where it is.
    pub in_place: bool,
}

impl Closures {
    pub fn find(&self, ty: &Type) -> Option<&ClosureType> {
        self.types.get(closure_name(ty)?)
    }

    fn is_idle(&self) -> bool {
        self.made.borrow().is_empty()
            && self.cells.borrow().is_empty()
            && self.sources.borrow().is_empty()
            && self.found.borrow().is_empty()
    }
}

/// The name of the enum, if the checked type is a closure.
pub(crate) fn closure_name(ty: &Type) -> Option<&str> {
    match ty {
        Type::Enum(key, _) => key.strip_prefix("m0::").filter(|name| name.starts_with(CLOSURE)),
        _ => None,
    }
}

/// The struct with the captures of a closure, by its layout key.
pub(crate) fn is_environment(key: &str) -> bool {
    key.rsplit("::").next().is_some_and(|name| name.starts_with(ENV))
}

/// The place of a variable that a closure and the code around it both change.
pub(crate) fn is_cell(ty: &Type) -> bool {
    matches!(ty, Type::Struct(_, name) if name.starts_with(CELL))
}

/// A closure, or the captures that a direct call of its function gets.
pub(crate) fn is_closure(ty: &Type) -> bool {
    match ty {
        Type::Pointer(env) => matches!(&**env, Type::Struct(_, key) if is_environment(key)),
        _ => closure_name(ty).is_some(),
    }
}

pub(crate) fn closure_type(symbol: &str) -> Type {
    Type::Enum(format!("m0::{symbol}"), symbol.to_string())
}

pub(crate) fn call_name(symbol: &str) -> String {
    format!("{CALL}{symbol}")
}

/// Does the function, given by its key, stand for a call of a closure?
pub(crate) fn is_closure_call(key: &str) -> bool {
    key.split_once("::").is_some_and(|(_, name)| name.starts_with(CALL) || name.starts_with(FN_VALUE))
}

pub(crate) fn closure_symbol(params: &[Type], ret: &Type) -> String {
    let params = params.iter().map(plain).collect();
    format!("{CLOSURE}{}", mangle_type(&Type::Closure { params, ret: Box::new(plain(ret)) }))
}

/// A plain enum is `m0.Color` before its type is checked and an enum later.
fn plain(ty: &Type) -> Type {
    match ty {
        Type::Enum(key, name) => match key.split_once("::") {
            Some((module, symbol)) if symbol == name && closure_name(ty).is_none() => {
                Type::Struct(Some(format!("__{module}")), name.clone())
            }
            _ => ty.clone(),
        },
        Type::Pointer(inner) => Type::Pointer(Box::new(plain(inner))),
        Type::Slice(inner) => Type::Slice(Box::new(plain(inner))),
        Type::Fn { params, ret } => Type::Fn { params: params.iter().map(plain).collect(), ret: Box::new(plain(ret)) },
        other => to_source(other),
    }
}

/// Declarations of an expansion that the modules get at its end.
pub(super) struct New<'a> {
    pub structs: &'a mut Vec<(usize, StructDecl)>,
    pub impls: &'a mut Vec<(usize, ImplDecl)>,
    pub functions: &'a mut Vec<(usize, FunctionDecl)>,
}

impl Monomorphizer {
    /// The enum of a closure type, whose parts are already expanded.
    pub(super) fn closure_enum(&mut self, params: &[Type], ret: &Type) -> Type {
        let symbol = closure_symbol(params, ret);
        if !self.generics.closures.types.contains_key(&symbol) {
            self.names.add_closure(&symbol, params, ret);
            let decl = EnumDecl {
                bounds: Vec::new(),
                is_interface: false,
                name: symbol.clone(),
                display_name: None,
                type_params: Vec::new(),
                variants: Vec::new(),
                span: Span::dummy(),
            };
            self.pending_enums.push((0, decl));
            let variants = vec![Source::Empty];
            let new = ClosureType { params: params.to_vec(), ret: ret.clone(), variants, is_written: false };
            self.generics.closures.types.insert(symbol.clone(), new);
        }
        closure_type(&symbol)
    }

    /// Function values without captures move to the module right away. The
    /// others get their type and wait for the checker.
    pub(super) fn settle_functions(&mut self, module: usize, scope: Scope, new: New) -> Result<(), CompileError> {
        let holder = (module, self.function.clone());
        let mut settle = Settle {
            mono: self, module, new, depth: 0, has_captures: false, named: None, waits: false, result: Ok(()),
        };
        scope.walk(&mut settle);
        let Settle { waits, result, .. } = settle;
        match waits {
            true => self.generics.closures.holders.insert(holder),
            false => self.generics.closures.holders.remove(&holder),
        };
        result
    }

    /// The closure type of a function value.
    fn closure_of(&mut self, module: usize, function: &FunctionDecl, span: Span, new: &mut New) -> Result<String, CompileError> {
        let params = function.params.iter().map(|p| p.ty.clone()).collect();
        let mut ty = Type::Closure { params, ret: Box::new(function.return_type.clone()) };
        self.rewrite_type(module, &mut ty, span, new.structs, new.impls)?;
        Ok(closure_name(&ty).expect("the enum of a closure type").to_string())
    }

    /// Everything the checker asked for. False: nothing.
    pub(super) fn expand_closures(&mut self, program: &mut Program) -> bool {
        if self.generics.closures.is_idle() {
            return false;
        }
        let found = self.generics.closures.found.take();
        self.generics.closures.captured.extend(found);
        let cells = self.generics.closures.cells.take();
        let made = self.generics.closures.made.take();
        for closure in made {
            self.lift_closure(program, closure);
        }
        let mut by_function: BTreeMap<(usize, String), HashMap<(String, usize), (String, Type)>> = BTreeMap::new();
        for (at, ty) in cells {
            let cell = self.cell(program, &ty);
            by_function.entry((at.module, at.function)).or_default().insert((at.name, at.start), (cell, ty));
        }
        for ((module, function), cells) in by_function {
            let mut boxer = Boxer { cells, known: HashMap::new(), open: Vec::new() };
            find_function(program, module, &function).walk(&mut boxer);
        }
        for (symbol, source) in self.generics.closures.sources.take() {
            self.add_source(&symbol, source);
        }
        true
    }

    fn add_source(&mut self, symbol: &str, source: Source) {
        let ty = self.generics.closures.types.get_mut(symbol).expect("a closure type of this program");
        if !ty.variants.contains(&source) {
            ty.variants.push(source);
            ty.is_written = false;
        }
    }

    fn cell(&mut self, program: &mut Program, ty: &Type) -> String {
        let name = format!("{CELL}{}", mangle_type(&plain(ty)));
        if self.generics.closures.known_cells.insert(name.clone()) {
            let decl = struct_decl(name.clone(), vec![("v".to_string(), plain(ty), owns(ty))], Span::dummy());
            program.modules[0].ast.structs.push(decl);
        }
        name
    }

    /// Turns `fn(x) { ... a ... }` into a struct with `a` and a function that
    /// gets it as its first argument.
    fn lift_closure(&mut self, program: &mut Program, closure: Closure) {
        let Closure { place: Place { module, function: holder, start }, span, captures, own_name } = closure;
        let id = place_name(span, &holder);
        let (name, env) = (format!("{FN_VALUE}{id}"), format!("{ENV}{id}"));
        let env_var = format!("__qed_env_{start}");
        let mut take = Take { start, depth: 0, taken: None, new: None };
        find_function(program, module, &holder).walk(&mut take);
        let Some(mut function) = take.taken else { return };
        let symbol = std::mem::replace(&mut function.name, name.clone());

        let has_env = !captures.is_empty();

        let source = Source::Closure { module, name: name.clone(), env: env.clone() };
        let mut inside = Inside {
            in_place: captures.iter().filter(|c| c.in_place).map(|c| c.name.clone()).collect(),
            own_name,
            function: name.clone(),
            env: has_env.then(|| env_var.clone()),
            whole: variant(&symbol, source.variant(), vec![var(&env_var, span)], span),
            open: Vec::new(),
        };
        Walker::new(&mut inside).function(&mut function);
        let new = if has_env {
            let mut stmts: Vec<Stmt> =
                captures.iter().filter(|c| !c.in_place).map(|c| define(&c.name, field(var(&env_var, span), &c.name))).collect();
            let at = function.body.span;
            let body = std::mem::replace(&mut function.body, block(Vec::new(), at));
            stmts.push(Stmt::Block(body));
            function.body.stmts.push(Stmt::Block(block(stmts, at)));
            let ty = Type::Pointer(Box::new(Type::Struct(in_module(module), env.clone())));
            function.params.insert(0, Param { name: env_var.clone(), ty, is_owned: false, default: None, span });

            let fields = captures.iter().map(|c| (c.name.clone(), plain(&c.ty), c.is_owned)).collect();
            program.modules[module].ast.structs.push(struct_decl(env.clone(), fields, span));
            self.names.add_shown(&env, format!("closure at line {}", span.line));
            self.names.add_shown(&env_var, format!("closure at line {}", span.line));
            let values = captures.iter().map(|c| (c.name.clone(), var(&c.name, span))).collect();
            let new = variant(&symbol, source.variant(), vec![new_struct(module, &env, values, span)], span);
            self.add_source(&symbol, source);
            new
        } else {
            var(&name, span)
        };
        program.modules[module].ast.functions.push(*function);
        let mut put = Take { start, depth: 0, taken: None, new: Some(new) };
        find_function(program, module, &holder).walk(&mut put);
        if has_env {
            let mut fixed = Fixed { start, depth: 0, id: None, written: HashSet::new() };
            find_function(program, module, &holder).walk(&mut fixed);
            if fixed.id.is_some_and(|id| !fixed.written.contains(&id)) {
                self.generics.closures.fixed.insert(Place { module, function: holder, start }, name);
            }
        }
    }

    /// Writes the enums and the functions that call them.
    pub(super) fn write_closures(&mut self, program: &mut Program) {
        for (symbol, ty) in &mut self.generics.closures.types {
            if std::mem::replace(&mut ty.is_written, true) {
                continue;
            }
            let ast = &mut program.modules[0].ast;
            let decl = ast.enums.iter_mut().find(|e| e.name == *symbol).expect("the enum of this type");
            decl.variants = ty.variants.iter().map(|source| ty.variant(source)).collect();
            let call = ty.call(symbol);
            match ast.functions.iter_mut().find(|f| f.name == call.name) {
                Some(known) => *known = call,
                None => ast.functions.push(call),
            }
        }
    }
}

/// Tells the function values of a program apart. A test has a space in its name.
fn place_name(span: Span, holder: &str) -> String {
    format!("{}_{}_{}", span.line, span.start, holder.replace(' ', "_"))
}

/// Values that something has to free need an owner.
pub(super) fn owns(ty: &Type) -> bool {
    !ty.is_numeric() && !matches!(ty, Type::Bool | Type::Ptr | Type::Fn { .. })
}

fn find_function<'a>(program: &'a mut Program, module: usize, name: &str) -> Scope<'a> {
    let ast = &mut program.modules[module].ast;
    if let Some(at) = (0..ast.tests.len()).find(|at| test_name(*at) == name) {
        return Scope::Body(&mut ast.tests[at].body);
    }
    Scope::Function(ast.functions.iter_mut().find(|f| f.name == name).expect("the checked function"))
}

