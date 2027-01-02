//! Interfaces, before the expansion of generics.
//!
//! `impl Shape for Circle` is checked against the interface and becomes a plain
//! `impl Circle`. Its methods take over the contracts of the interface, so the
//! prover checks every implementation against them.
//!
//! The type `Shape` itself becomes an enum with one variant for each type that
//! has the interface: `*Circle` for a struct, the value for an enum. The tag
//! selects the method. The methods of this enum have only the contracts of the
//! interface, and a caller knows nothing else. Ownership, drops and proofs are
//! those of an enum.
use std::collections::{HashMap, HashSet};

use crate::diagnostics::{CompileError, Span};
use crate::syntax::ast::*;
use crate::syntax::loader::{LoadedModule, Program};

use super::mono::subst_type;

mod contract;
pub(super) mod dispatch;

/// A module and a name in it.
pub(super) type Item = (usize, String);

#[derive(Debug, Default)]
pub(super) struct Interfaces {
    known: HashSet<Item>,
    /// A type and an interface that it has.
    has: HashSet<(Item, Item)>,
}

/// A type that has an interface.
struct Member {
    owner: Item,
    is_enum: bool,
}

impl Interfaces {
    pub fn is_known(&self, module: usize, name: &str) -> bool {
        self.known.contains(&(module, name.to_string()))
    }

    pub fn has(&self, owner: &Item, interface: &Item) -> bool {
        // A value of the interface has it too.
        owner == interface || self.has.contains(&(owner.clone(), interface.clone()))
    }

    pub fn lower(program: &mut Program) -> Result<Self, CompileError> {
        let mut out = Self::default();
        let mut decls: HashMap<Item, InterfaceDecl> = HashMap::new();
        for module in &program.modules {
            for decl in &module.ast.interfaces {
                let types = module.ast.structs.iter().map(|s| &s.name).chain(module.ast.enums.iter().map(|e| &e.name));
                let item = (module.id, decl.name.clone());
                if types.into_iter().any(|name| *name == decl.name) || decls.contains_key(&item) {
                    return Err(error(module, "E0300", decl.span, format!("duplicate type '{}'", decl.name))
                        .with_hint("give the interface another name"));
                }
                decl.methods.iter().try_for_each(|method| contract::check(module, method))?;
                out.known.insert(item.clone());
                decls.insert(item, decl.clone());
            }
        }
        if decls.is_empty() && program.modules.iter().all(|m| m.ast.impls.iter().all(|i| i.interface.is_none())) {
            return Ok(out);
        }
        let mut members: HashMap<Item, Vec<Member>> = HashMap::new();
        for id in 0..program.modules.len() {
            let mut impls = std::mem::take(&mut program.modules[id].ast.impls);
            out.implement(program, id, &decls, &mut impls, &mut members)?;
            program.modules[id].ast.impls = impls;
        }
        let mut ordered: Vec<_> = decls.iter().collect();
        ordered.sort_by_key(|(item, _)| (*item).clone());
        for (item, decl) in ordered.into_iter().filter(|(_, decl)| !decl.bound_only) {
            let methods = decl.methods.iter().map(|m| settled(&program.modules[item.0], m)).collect();
            let decl = InterfaceDecl { methods, ..decl.clone() };
            let (values, methods) = dispatch::values(&decl, members.get(item).map_or(&[][..], Vec::as_slice));
            let ast = &mut program.modules[item.0].ast;
            ast.enums.push(values);
            ast.impls.push(methods);
        }
        keep_bound_only(program, &decls);
        Ok(out)
    }

    /// Checks the blocks `impl ... for ...` of a module.
    fn implement(
        &mut self,
        program: &Program,
        id: usize,
        decls: &HashMap<Item, InterfaceDecl>,
        impls: &mut [ImplDecl],
        members: &mut HashMap<Item, Vec<Member>>,
    ) -> Result<(), CompileError> {
        let module = &program.modules[id];
        let mut work = Vec::new();
        for (at, imp) in impls.iter_mut().enumerate() {
            let Some(interface) = &imp.interface else {
                if self.is_known(id, &imp.struct_name) {
                    let message = format!("'{}' is an interface and cannot get methods here", imp.struct_name);
                    return Err(error(module, "E0326", imp.span, message)
                        .with_hint("declare the method in the interface, or write a function"));
                }
                continue;
            };
            let item = find(module, interface, &self.known)?;
            let decl = &decls[&item];
            let is_enum = check_target(module, imp)?;
            let owner = (id, imp.struct_name.clone());
            if !self.has.insert((owner.clone(), item.clone())) {
                let message = format!("'{}' has the interface '{}' twice", imp.struct_name, decl.name);
                return Err(error(module, "E0326", imp.span, message).with_hint("join the two blocks"));
            }
            if let Some(extra) = imp.methods.iter().find(|m| decl.methods.iter().all(|d| d.name != m.name)) {
                let message = format!("the interface '{}' has no method '{}'", decl.name, extra.name);
                return Err(error(module, "E0326", extra.span, message)
                    .with_hint(format!("write it in a block of its own: `impl {} {{ ... }}`", imp.struct_name)));
            }
            let source = &program.modules[item.0];
            for method in &mut imp.methods {
                let wanted = decl.methods.iter().find(|d| d.name == method.name).expect("extra methods are errors");
                check_signature(source, wanted, module, method, decl, &imp.struct_name, &imp.type_params)?;
                contract::take_over(module, wanted, method, decl, &imp.struct_name, true)?;
            }
            if imp.type_params.is_empty() {
                members.entry(item.clone()).or_default().push(Member { owner, is_enum });
            }
            work.push((at, item));
        }
        // A method may also stand in another block of the type.
        for (at, item) in work {
            let (decl, source) = (&decls[&item], &program.modules[item.0]);
            let (name, span) = (impls[at].struct_name.clone(), impls[at].span);
            let mut missing = Vec::new();
            for wanted in &decl.methods {
                if impls[at].methods.iter().any(|m| m.name == wanted.name) {
                    continue;
                }
                let others = impls.iter_mut().filter(|other| other.struct_name == name);
                let found = others.flat_map(|other| {
                    let params = &other.type_params;
                    other.methods.iter_mut().map(move |method| (method, params))
                });
                let Some((method, params)) = found.into_iter().find(|(m, _)| m.name == wanted.name) else {
                    missing.push(format!("`{}`", signature(wanted, SELF_TYPE)));
                    continue;
                };
                check_signature(source, wanted, module, method, decl, &name, params)?;
                contract::take_over(module, wanted, method, decl, &name, false)?;
            }
            if !missing.is_empty() {
                let message = format!("'{name}' does not have every method of '{}', missing: {}", decl.name, missing.join(", "));
                return Err(error(module, "E0326", span, message)
                    .with_hint(format!("add {} to `impl {} for {name}`", if missing.len() == 1 { "it" } else { "them" }, decl.name)));
            }
        }
        Ok(())
    }
}

pub(super) fn error(module: &LoadedModule, code: &'static str, span: Span, message: impl Into<String>) -> CompileError {
    CompileError::with_span(code, &module.display_name, &module.source, span, message)
}

fn find(module: &LoadedModule, wanted: &InterfaceRef, known: &HashSet<Item>) -> Result<Item, CompileError> {
    let name = &wanted.name;
    let id = match &wanted.module {
        Some(alias) => module.imports.get(alias).copied(),
        None if known.contains(&(module.id, name.clone())) => Some(module.id),
        None => module.imported_symbols.get(name).map(|(id, _)| *id),
    };
    id.map(|id| (id, name.clone())).filter(|item| known.contains(item)).ok_or_else(|| {
        error(module, "E0307", wanted.span, format!("unknown interface '{name}'"))
            .with_hint(format!("declare it, `interface {name} {{ ... }}`, or import it"))
    })
}

/// Is the target an enum? It has to be a type of this module.
fn check_target(module: &LoadedModule, imp: &ImplDecl) -> Result<bool, CompileError> {
    let name = &imp.struct_name;
    let as_enum = module.ast.enums.iter().find(|e| e.name == *name).map(|e| &e.type_params);
    let as_struct = module.ast.structs.iter().find(|s| s.name == *name).map(|s| &s.type_params);
    let Some(params) = as_enum.or(as_struct) else {
        let message = format!("'{name}' is not a struct or an enum of this module");
        return Err(error(module, "E0326", imp.span, message)
            .with_hint("an interface is implemented in the module of the type"));
    };
    let own: Vec<Type> = imp.type_params.iter().map(|p| Type::Struct(None, p.clone())).collect();
    if params.len() != own.len() || imp.struct_type_args != own {
        let list = if params.is_empty() { String::new() } else { format!("<{}>", params.join(", ")) };
        let message = format!("the interface has to be implemented for every '{name}{list}'");
        return Err(error(module, "E0326", imp.span, message)
            .with_hint(format!("write `impl{list} ... for {name}{list}`")));
    }
    Ok(as_enum.is_some())
}

/// `fn scale(self, by: float) -> bool`
/// `self` has its type only if that is not a pointer to `owner`.
fn signature(method: &FunctionDecl, owner: &str) -> String {
    let params: Vec<String> = method
        .params
        .iter()
        .map(|p| {
            let own = if p.is_owned { "own " } else { "" };
            let usual = |ty: &Type| matches!(ty, Type::Struct(_, name) | Type::Generic(_, name, _) if name == owner);
            let short = p.name == "self" && matches!(&p.ty, Type::Pointer(ty) if usual(ty));
            if short { format!("{own}self") } else { format!("{own}{}: {}", p.name, p.ty) }
        })
        .collect();
    let returns = if method.return_type == Type::Void { String::new() } else { format!(" -> {}", method.return_type) };
    format!("fn {}({}){returns}", method.name, params.join(", "))
}

fn check_signature(
    source: &LoadedModule,
    wanted: &FunctionDecl,
    module: &LoadedModule,
    method: &FunctionDecl,
    decl: &InterfaceDecl,
    owner: &str,
    type_params: &[String],
) -> Result<(), CompileError> {
    let whole = if type_params.is_empty() {
        Type::Struct(Some(format!("__m{}", module.id)), owner.to_string())
    } else {
        let args = type_params.iter().map(|p| Type::Struct(None, p.clone())).collect();
        Type::Generic(Some(format!("__m{}", module.id)), owner.to_string(), args)
    };
    let own_type = HashMap::from([(SELF_TYPE.to_string(), whole.clone())]);
    let wants = |ty: &Type| subst_type(&canonical(source, &[SELF_TYPE.to_string()], ty), &own_type);
    let gives = |ty: &Type| canonical(module, type_params, ty);
    let pairs = wanted.params.iter().zip(&method.params);
    let same = method.type_params.is_empty()
        && wanted.params.len() == method.params.len()
        && method.params.first().is_some_and(|p| p.name == "self" && gives(&p.ty) == Type::Pointer(Box::new(whole.clone())))
        && pairs.clone().all(|(a, b)| a.is_owned == b.is_owned)
        && pairs.skip(1).all(|(a, b)| wants(&a.ty) == gives(&b.ty))
        && wants(&wanted.return_type) == gives(&method.return_type);
    if same {
        return Ok(());
    }
    let message = format!("'{owner}.{}' does not fit the interface '{}'", method.name, decl.name);
    Err(error(module, "E0326", method.span, message)
        .with_hint(format!("the interface wants `{}`, found `{}`", signature(wanted, SELF_TYPE), signature(method, owner))))
}

/// The type with the number of its module in every name, except for `free`.
fn canonical(module: &LoadedModule, free: &[String], ty: &Type) -> Type {
    let place = |alias: &Option<String>, name: &String| {
        let ast = &module.ast;
        let is_own = ast.structs.iter().map(|s| &s.name)
            .chain(ast.enums.iter().map(|e| &e.name))
            .chain(ast.interfaces.iter().map(|i| &i.name))
            .any(|own| own == name);
        let id = match alias {
            Some(alias) => module.imports.get(alias).copied(),
            None if is_own => Some(module.id),
            None => module.imported_symbols.get(name).map(|(id, _)| *id),
        };
        id.map(|id| format!("__m{id}")).or_else(|| alias.clone())
    };
    let inside = |ty: &Type| canonical(module, free, ty);
    match ty {
        Type::Struct(None, name) if free.contains(name) => ty.clone(),
        Type::Struct(alias, name) => Type::Struct(place(alias, name), name.clone()),
        Type::Generic(alias, name, args) => {
            Type::Generic(place(alias, name), name.clone(), args.iter().map(inside).collect())
        }
        Type::Pointer(inner) => Type::Pointer(Box::new(inside(inner))),
        Type::Slice(inner) => Type::Slice(Box::new(inside(inner))),
        Type::Fn { params, ret } => Type::Fn { params: params.iter().map(inside).collect(), ret: Box::new(inside(ret)) },
        other => other.clone(),
    }
}

fn settled(module: &LoadedModule, method: &FunctionDecl) -> FunctionDecl {
    let mut method = method.clone();
    method.return_type = canonical(module, &[], &method.return_type);
    for param in &mut method.params {
        param.ty = canonical(module, &[], &param.ty);
    }
    method
}

/// From here on `interfaces` only explains why a name is not a type.
fn keep_bound_only(program: &mut Program, decls: &HashMap<Item, InterfaceDecl>) {
    for module in &mut program.modules {
        let mut seen = Vec::new();
        for ((id, name), decl) in decls.iter().filter(|(_, decl)| decl.bound_only) {
            // Expanded generics name the module by its number.
            seen.push(InterfaceDecl { name: format!("__m{id}.{name}"), ..decl.clone() });
            if *id == module.id || module.imported_symbols.get(name).is_some_and(|(from, _)| from == id) {
                seen.push(decl.clone());
            }
            for (alias, _) in module.imports.iter().filter(|(_, from)| *from == id) {
                seen.push(InterfaceDecl { name: format!("{alias}.{name}"), ..decl.clone() });
            }
        }
        module.ast.interfaces = seen;
    }
}
