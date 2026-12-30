//! Type arguments that a call leaves out: `max(a, b)` for `max<int>(a, b)`.
//!
//! Generic code is expanded before the types of values are known. So the
//! checker finds the arguments, asks for them here, and the program is
//! expanded and checked once more. A program without such calls takes one round.
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use crate::diagnostics::Span;
use crate::syntax::ast::{EnumDecl, FunctionDecl, StructDecl, Type};
use crate::syntax::loader::Library;

use super::closures::{closure_symbol, closure_type, Closures};
use super::mono::{mangle_name, subst_type};

/// A generic function or struct without its type arguments, at one place of
/// one (already expanded) function.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) struct Place {
    pub module: usize,
    pub function: String,
    pub start: usize,
}

/// A function that the compiler writes for a type, see `checker/show.rs`,
/// `checker/{equal,clone,key}.rs`.
pub(crate) struct Written {
    pub ty: Type,
    /// So many of the first parameters have the type `ty` instead.
    pub typed: usize,
    /// It returns a value of the type `ty` too.
    pub returns: bool,
    pub text: String,
}

/// A generic function of a library module. The type of the elements comes
/// first in `args`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) struct Method {
    pub module: usize,
    pub name: &'static str,
    pub args: Vec<Type>,
}

pub(crate) struct Request {
    pub place: Place,
    pub span: Span,
    pub name: String,
    pub args: Vec<Type>,
}

/// What the expansion knows about generic declarations.
#[derive(Default)]
pub(crate) struct Generics {
    pub functions: HashMap<(usize, String), FunctionDecl>,
    pub structs: HashMap<(usize, String), StructDecl>,
    pub enums: HashMap<(usize, String), EnumDecl>,
    /// The template and the arguments of `Vec__int`.
    pub instances: HashMap<(usize, String), (String, Vec<Type>)>,
    /// The instances of generic functions.
    pub expanded: HashSet<(usize, String)>,
    pub requests: RefCell<Vec<Request>>,
    /// By the module and the name of the function.
    pub written: RefCell<BTreeMap<(usize, String), Written>>,
    /// Instances of library functions that methods need, see `checker/list.rs`,
    /// and the names of those that exist.
    pub wanted: RefCell<Vec<Method>>,
    pub methods: HashMap<Method, String>,
    /// See `Program::library`.
    pub library: [Option<usize>; 3],
    pub wanted_library: RefCell<BTreeSet<Library>>,
    pub closures: Closures,
}

impl Generics {
    /// `Box<int>` for example. Its symbol has the arguments in it.
    pub fn is_generic_type(&self, ty: &Type) -> bool {
        let owner = match ty {
            Type::Struct(Some(module), name) => module_id(module).map(|id| (id, name.clone())),
            Type::Enum(key, _) => key.split_once("::").and_then(|(module, name)| Some((module_id(module)?, name.to_string()))),
            _ => None,
        };
        owner.is_some_and(|owner| self.instances.contains_key(&owner))
    }

    /// Was the function written for any type?
    pub fn is_instance(&self, module: usize, function: &str) -> bool {
        let of_type = |method: &str| {
            let mut types = self.instances.keys().filter(|(id, _)| *id == module);
            types.any(|(_, name)| method.strip_prefix(name.as_str()).is_some_and(|rest| rest.starts_with("__")))
        };
        self.expanded.contains(&(module, function.to_string())) || function.strip_prefix("__impl_").is_some_and(of_type)
    }
}

/// The type parameters found so far.
#[derive(Clone)]
pub(crate) struct Bindings<'a> {
    generics: &'a Generics,
    params: &'a [String],
    pub found: HashMap<String, Type>,
    /// A parameter that two arguments want to be different types.
    pub conflict: Option<(String, Type, Type)>,
}

impl<'a> Bindings<'a> {
    pub fn new(generics: &'a Generics, params: &'a [String]) -> Self {
        Self { generics, params, found: HashMap::new(), conflict: None }
    }

    pub fn missing(&self) -> Option<&'a String> {
        self.params.iter().find(|p| !self.found.contains_key(*p))
    }

    /// Does the type mention a parameter that is not known yet?
    pub fn needs(&self, ty: &Type) -> bool {
        match ty {
            Type::Struct(None, name) => self.params.contains(name) && !self.found.contains_key(name),
            Type::Pointer(inner) | Type::Slice(inner) => self.needs(inner),
            Type::Generic(_, _, args) => args.iter().any(|a| self.needs(a)),
            Type::Fn { params, ret } | Type::Closure { params, ret } => params.iter().any(|p| self.needs(p)) || self.needs(ret),
            _ => false,
        }
    }

    /// Reads the parameters of `declared` off the type of a value.
    pub fn learn(&mut self, declared: &Type, actual: &Type) {
        match (declared, actual) {
            (Type::Struct(None, name), _) if self.params.contains(name) => {
                let actual = to_source(actual);
                match self.found.get(name) {
                    None => {
                        self.found.insert(name.clone(), actual);
                    }
                    Some(known) if *known != actual && self.conflict.is_none() => {
                        self.conflict = Some((name.clone(), known.clone(), actual));
                    }
                    Some(_) => {}
                }
            }
            (Type::Pointer(declared), Type::Pointer(actual)) | (Type::Slice(declared), Type::Slice(actual)) => {
                self.learn(declared, actual);
            }
            (Type::Fn { params, ret }, Type::Fn { params: actual, ret: actual_ret }) => {
                params.iter().zip(actual).for_each(|(p, a)| self.learn(p, a));
                self.learn(ret, actual_ret);
            }
            // The type of a closure, or a function that will turn into one.
            (Type::Closure { params, ret }, Type::Enum(..) | Type::Fn { .. }) => {
                let generics = self.generics;
                let (known, known_ret) = match actual {
                    Type::Fn { params, ret } => (params, &**ret),
                    _ => match generics.closures.find(actual) {
                        Some(closure) => (&closure.params, &closure.ret),
                        None => return,
                    },
                };
                params.iter().zip(known).for_each(|(p, a)| self.learn(p, a));
                self.learn(ret, known_ret);
            }
            (Type::Generic(_, name, args), _) => {
                let instance = match actual {
                    Type::Struct(Some(module), name) => module_id(module).map(|id| (id, name.clone())),
                    Type::Enum(key, _) => {
                        key.split_once("::").and_then(|(m, name)| Some((module_id(m)?, name.to_string())))
                    }
                    _ => None,
                };
                let generics = self.generics;
                let Some((template, known)) = instance.and_then(|key| generics.instances.get(&key)) else { return };
                if template == name {
                    args.iter().zip(known).for_each(|(declared, actual)| self.learn(declared, actual));
                }
            }
            _ => {}
        }
    }

    /// The checked form of a declared type, if it is already expanded.
    pub fn apply(&self, module: usize, declared: &Type) -> Option<Type> {
        self.settle(module, &subst_type(declared, &self.found))
    }

    fn settle(&self, module: usize, ty: &Type) -> Option<Type> {
        Some(match ty {
            Type::Pointer(inner) => Type::Pointer(Box::new(self.settle(module, inner)?)),
            Type::Slice(inner) => Type::Slice(Box::new(self.settle(module, inner)?)),
            Type::Struct(Some(alias), name) if alias.starts_with("__m") => {
                Type::Struct(Some(alias[2..].to_string()), name.clone())
            }
            Type::Generic(None, name, args) => {
                let symbol = mangle_name(name, args);
                let id = [module].into_iter().chain(self.generics.instances.keys().map(|k| k.0));
                let mut found = id.filter(|id| self.generics.instances.contains_key(&(*id, symbol.clone())));
                let id = found.next()?;
                if !self.generics.structs.contains_key(&(id, name.clone())) {
                    return Some(Type::Enum(format!("m{id}::{symbol}"), name.clone()));
                }
                Type::Struct(Some(format!("m{id}")), symbol)
            }
            Type::Closure { params, ret } => {
                let params: Option<Vec<_>> = params.iter().map(|p| self.settle(module, p)).collect();
                let symbol = closure_symbol(&params?, &self.settle(module, ret)?);
                self.generics.closures.types.contains_key(&symbol).then(|| closure_type(&symbol))?
            }
            Type::Struct(..) | Type::Generic(..) | Type::Fn { .. } => return None,
            plain => plain.clone(),
        })
    }
}

pub(super) fn module_id(module: &str) -> Option<usize> {
    module.strip_prefix("__m").or(module.strip_prefix('m'))?.parse().ok()
}

/// A checked type as it stands in the program during the expansion.
pub(super) fn to_source(ty: &Type) -> Type {
    match ty {
        Type::Pointer(inner) => Type::Pointer(Box::new(to_source(inner))),
        Type::Slice(inner) => Type::Slice(Box::new(to_source(inner))),
        Type::Struct(Some(module), name) if !module.starts_with("__") => {
            Type::Struct(Some(format!("__{module}")), name.clone())
        }
        // Written types name an enum like a struct, unless it is an instance of
        // a generic one: `Option.Some(item)` has to be the same `Option<Item>`.
        Type::Enum(key, _) => match key.split_once("::") {
            Some((module, name)) if !name.contains("__") => Type::Struct(Some(format!("__{module}")), name.to_string()),
            _ => ty.clone(),
        },
        Type::Fn { params, ret } => {
            Type::Fn { params: params.iter().map(to_source).collect(), ret: Box::new(to_source(ret)) }
        }
        other => other.clone(),
    }
}
