use std::collections::{HashMap, HashSet};

use crate::diagnostics::{CompileError, Span};
use crate::syntax::ast::*;
use crate::syntax::captures::Scope;
use crate::syntax::lexer::Lexer;
use crate::syntax::loader::Program;
use crate::syntax::parser::Parser;

use super::closures::New;
use super::infer::{Generics, Method, Place};
use super::interface::Interfaces;
use super::names::Names;

// Bound both depth and breadth. A recursive template can grow its arguments
// or fan out into many distinct specializations within a single round.
const MAX_ROUNDS: usize = 16;
const MAX_SPECIALIZATIONS: usize = 4096;
const MAX_SYMBOL_BYTES: usize = 16 * 1024;

/// Monomorphizes all generic structs, impl blocks, and functions into concrete AST
/// declarations, and lowers all concrete `impl Struct { fn m(...) }` methods into
/// module functions named `__impl_<Struct>__<method>`.
///
/// Calls without type arguments wait for the checker, see `infer.rs`.
pub(crate) struct Monomorphizer {
    pub generics: Generics,
    pub names: Names,
    /// Type arguments that the checker found, until their call takes them.
    inferred: HashMap<Place, Vec<Type>>,
    /// The function that is rewritten now.
    pub(super) function: String,
    /// It has function values in it.
    has_functions: bool,
    round: usize,
    impl_templates: HashMap<(usize, String), Vec<ImplDecl>>,
    interfaces: Interfaces,
    instantiated_structs: HashSet<(usize, String)>,
    instantiated_enums: HashSet<(usize, String)>,
    pub(super) pending_enums: Vec<(usize, EnumDecl)>,
    imports_by_mod: Vec<HashMap<String, usize>>,
    imported_symbols_by_mod: Vec<HashMap<String, usize>>,
    local_types_by_mod: Vec<HashSet<String>>,
    mod_meta: Vec<(String, String)>,
}

/// Stands for the name of a function in `Place`.
pub(crate) fn test_name(index: usize) -> String {
    format!("test {index}")
}

impl Monomorphizer {
    /// Expands the program as far as its own type arguments go.
    pub fn expand(program: &mut Program) -> Result<Self, CompileError> {
        let interfaces = Interfaces::lower(program)?;
        let mut mono = Self { interfaces, ..Self::new(program)? };
        mono.run(program)?;
        lower_concrete_impls(program);
        mono.write_closures(program);
        Ok(mono)
    }

    /// Expands it further with what the checker found. False: nothing to do.
    pub fn expand_inferred(&mut self, program: &mut Program) -> Result<bool, CompileError> {
        let requests = self.generics.requests.take();
        let written = self.generics.written.take();
        let methods = self.generics.wanted.take();
        let closures = self.expand_closures(program);
        if requests.is_empty() && written.is_empty() && methods.is_empty() && !closures {
            return Ok(false);
        }
        for method in methods {
            self.expand_method(program, method)?;
        }
        for ((module, _), new) in written {
            let file = &self.mod_meta[module].0;
            let tokens = Lexer::new(file, &new.text).tokenize()?;
            let mut ast = Parser::new(file, &new.text, tokens).parse_module()?;
            for param in &mut ast.functions[0].params[..new.typed] {
                param.ty = new.ty.clone();
            }
            if new.returns {
                ast.functions[0].return_type = new.ty.clone();
            }
            program.modules[module].ast.functions.append(&mut ast.functions);
        }
        self.inferred = requests.iter().map(|r| (r.place.clone(), r.args.clone())).collect();
        self.run(program)?;
        lower_concrete_impls(program);
        self.write_closures(program);
        match requests.iter().find(|r| self.inferred.contains_key(&r.place)) {
            None => Ok(true),
            Some(r) => Err(self
                .err(r.place.module, "E0322", r.span, format!("'{}' needs type arguments here", r.name))
                .with_hint(format!("name them: `{}<int>(...)`", r.name))),
        }
    }

    fn expand_method(&mut self, program: &mut Program, method: Method) -> Result<(), CompileError> {
        let (mut structs, mut impls, mut functions) = Default::default();
        let (module, name) = self.instantiate_fn(
            method.module, &None, method.name, &method.args, Span::dummy(), &mut structs, &mut impls, &mut functions,
        )?;
        structs.into_iter().for_each(|(id, item)| program.modules[id].ast.structs.push(item));
        impls.into_iter().for_each(|(id, item)| program.modules[id].ast.impls.push(item));
        functions.into_iter().for_each(|(id, item)| program.modules[id].ast.functions.push(item));
        debug_assert_eq!(module, method.module);
        self.generics.methods.insert(method, name);
        Ok(())
    }

    fn take_inferred(&mut self, module: usize, span: Span, args: &mut Vec<Type>) {
        if args.is_empty() && !self.inferred.is_empty() {
            let place = Place { module, function: self.function.clone(), start: span.start };
            args.extend(self.inferred.remove(&place).into_iter().flatten());
        }
    }

    fn new(program: &Program) -> Result<Self, CompileError> {
        let mut struct_templates = HashMap::new();
        let mut enum_templates = HashMap::new();
        let mut impl_templates: HashMap<(usize, String), Vec<ImplDecl>> = HashMap::new();
        let mut fn_templates = HashMap::new();
        let mut imports_by_mod = Vec::with_capacity(program.modules.len());
        let mut imported_symbols_by_mod = Vec::with_capacity(program.modules.len());
        let mut local_types_by_mod = Vec::with_capacity(program.modules.len());
        let mut mod_meta = Vec::with_capacity(program.modules.len());

        for m in &program.modules {
            // Templates disappear before ordinary declaration checking.
            // Reject duplicate parameters before building substitution maps.
            let check_params = |params: &[String], span: Span| {
                let mut seen = HashSet::new();
                for param in params {
                    if !seen.insert(param) {
                        return Err(CompileError::with_span(
                            "E0322", &m.display_name, &m.source, span,
                            format!("duplicate type parameter '{param}'"),
                        ));
                    }
                }
                Ok(())
            };
            imports_by_mod.push(m.imports.clone());
            imported_symbols_by_mod.push(
                m.imported_symbols
                    .iter()
                    .map(|(k, &(tid, _))| (k.clone(), tid))
                    .collect(),
            );
            let mut ltypes = HashSet::new();
            let structs = m.ast.structs.iter().map(|s| (&s.name, &s.type_params, s.span));
            let enums = m.ast.enums.iter().map(|e| (&e.name, &e.type_params, e.span));
            for (name, params, span) in structs.chain(enums) {
                check_params(params, span)?;
                if !ltypes.insert(name.clone()) {
                    return Err(CompileError::with_span(
                        "E0300", &m.display_name, &m.source, span,
                        format!("duplicate type '{name}'"),
                    ));
                }
            }
            local_types_by_mod.push(ltypes);
            mod_meta.push((m.display_name.clone(), m.source.clone()));
            for s in &m.ast.structs {
                if !s.type_params.is_empty() {
                    struct_templates.insert((m.id, s.name.clone()), s.clone());
                }
            }
            for e in &m.ast.enums {
                if !e.type_params.is_empty() {
                    enum_templates.insert((m.id, e.name.clone()), e.clone());
                }
            }
            for imp in &m.ast.impls {
                let is_known = |name: &String| {
                    local_types_by_mod[local_types_by_mod.len() - 1].contains(name) || m.imported_symbols.contains_key(name)
                };
                let unknown = imp.struct_type_args.iter().find_map(|arg| match arg {
                    Type::Struct(None, name) if !imp.type_params.contains(name) && !is_known(name) => Some(name),
                    _ => None,
                });
                if let Some(name) = unknown {
                    let list = imp.struct_type_args.iter().map(Type::to_string).collect::<Vec<_>>().join(", ");
                    return Err(CompileError::with_span(
                        "E0307", &m.display_name, &m.source, imp.span,
                        format!("unknown type '{name}'"),
                    )
                    .with_hint(format!("declare a type parameter after `impl`: `impl<{list}> {}<{list}>`", imp.struct_name)));
                }
                if !imp.type_params.is_empty() {
                    check_params(&imp.type_params, imp.span)?;
                    impl_templates
                        .entry((m.id, imp.struct_name.clone()))
                        .or_default()
                        .push(imp.clone());
                }
            }
            for f in &m.ast.functions {
                if !f.type_params.is_empty() {
                    check_params(&f.type_params, f.span)?;
                    if fn_templates.insert((m.id, f.name.clone()), f.clone()).is_some() {
                        return Err(CompileError::with_span(
                            "E0302", &m.display_name, &m.source, f.span,
                            format!("duplicate generic function '{}'", f.name),
                        ));
                    }
                }
            }
        }

        Ok(Self {
            generics: Generics {
                functions: fn_templates,
                structs: struct_templates,
                enums: enum_templates,
                library: program.library,
                ..Default::default()
            },
            names: Names::default(),
            inferred: HashMap::new(),
            function: String::new(),
            has_functions: false,
            round: 0,
            impl_templates,
            interfaces: Interfaces::default(),
            instantiated_structs: HashSet::new(),
            instantiated_enums: HashSet::new(),
            pending_enums: Vec::new(),
            imports_by_mod,
            imported_symbols_by_mod,
            local_types_by_mod,
            mod_meta,
        })
    }

    fn err(&self, mod_id: usize, code: &'static str, span: Span, msg: impl Into<String>) -> CompileError {
        let (file, src) = &self.mod_meta[mod_id];
        CompileError::with_span(code, file, src, span, msg)
    }

    /// The type arguments have the interfaces that the declaration asks for.
    fn check_bounds(
        &self,
        module: usize,
        bounds: &[Bound],
        params: &[String],
        args: &[Type],
        caller: usize,
        span: Span,
    ) -> Result<(), CompileError> {
        for bound in bounds {
            let at = params.iter().position(|p| *p == bound.param).expect("the parser saw the parameter");
            let wanted = &bound.interface;
            let target = self.resolve_target_mod_for_symbol(
                module, &wanted.module, &wanted.name, self.interfaces.is_known(module, &wanted.name), wanted.span,
            )?;
            if !self.interfaces.is_known(target, &wanted.name) {
                let message = format!("unknown interface '{}'", wanted.name);
                return Err(self.err(module, "E0307", wanted.span, message)
                    .with_hint("a bound names an interface: `fn total<T: Shape>(shape: T)`"));
            }
            let Some(owner) = self.declared_type(&args[at]) else {
                let message = format!("'{}' cannot have the interface '{}'", self.names.shown(&args[at]), wanted.name);
                return Err(self.err(caller, "E0326", span, message)
                    .with_hint("only structs and enums have interfaces: put the value into one"));
            };
            if !self.interfaces.has(&owner, &(target, wanted.name.clone())) {
                let message = format!("'{}' does not have the interface '{}'", owner.1, wanted.name);
                return Err(self.err(caller, "E0326", span, message)
                    .with_hint(format!("write `impl {} for {} {{ ... }}` next to the type", wanted.name, owner.1)));
            }
        }
        Ok(())
    }

    /// The module and the name in the declaration of a struct or an enum.
    fn declared_type(&self, ty: &Type) -> Option<(usize, String)> {
        let owner = match ty.pointee() {
            Type::Struct(Some(alias), name) => (alias.strip_prefix("__m")?.parse().ok()?, name.clone()),
            Type::Enum(key, _) => {
                let (module, name) = key.strip_prefix('m')?.split_once("::")?;
                (module.parse().ok()?, name.to_string())
            }
            _ => return None,
        };
        Some(match self.generics.instances.get(&owner) {
            Some((template, _)) => (owner.0, template.clone()),
            None => owner,
        })
    }

    fn check_growth(&self, module: usize, span: Span, name: &str, symbol: &str) -> Result<(), CompileError> {
        let count = self.instantiated_structs.len() + self.instantiated_enums.len()
            + self.generics.expanded.len();
        if self.round >= MAX_ROUNDS || count > MAX_SPECIALIZATIONS || symbol.len() > MAX_SYMBOL_BYTES {
            return Err(self.err(
                module, "E0322", span,
                format!("generic specialization limit exceeded while expanding '{name}'"),
            ).with_hint("check for recursive instantiations that grow or change type arguments"));
        }
        Ok(())
    }

    fn run(&mut self, program: &mut Program) -> Result<(), CompileError> {
        // Remove uninstantiated generic templates from modules before fixed-point rewriting
        for m in &mut program.modules {
            m.ast.structs.retain(|s| s.type_params.is_empty());
            m.ast.enums.retain(|e| e.type_params.is_empty());
            m.ast.impls.retain(|i| i.type_params.is_empty());
            m.ast.functions.retain(|f| f.type_params.is_empty());
        }

        // Fixed-point loop: rewrite all non-generic items & newly instantiated concrete items
        // Allow a final pass that resolves references to existing instances
        // but diagnoses any further growth at the offending use site.
        for round in 0..=MAX_ROUNDS {
            self.round = round;
            let mut new_structs: Vec<(usize, StructDecl)> = Vec::new();
            let mut new_impls: Vec<(usize, ImplDecl)> = Vec::new();
            let mut new_fns: Vec<(usize, FunctionDecl)> = Vec::new();

            for m in &mut program.modules {
                let mid = m.id;
                for c in &mut m.ast.consts {
                    if let Some(ty) = &mut c.ty {
                        self.rewrite_type(mid, ty, c.span, &mut new_structs, &mut new_impls)?;
                    }
                }
                for s in &mut m.ast.structs {
                    for f in &mut s.fields {
                        // A closure belongs to the object that holds it.
                        f.is_owned |= matches!(f.ty, Type::Closure { .. });
                        self.rewrite_type(
                            mid,
                            &mut f.ty,
                            f.span,
                            &mut new_structs,
                            &mut new_impls,
                        )?;
                    }
                }
                for e in &mut m.ast.enums {
                    for v in &mut e.variants {
                        if let Some(pt) = &mut v.payload {
                            self.rewrite_type(mid, pt, v.span, &mut new_structs, &mut new_impls)?;
                        }
                    }
                }
                for imp in &mut m.ast.impls {
                    for meth in &mut imp.methods {
                        self.function = method_name(&imp.struct_name, &meth.name);
                        self.rewrite_fn(
                            mid,
                            meth,
                            &mut new_structs,
                            &mut new_impls,
                            &mut new_fns,
                        )?;
                    }
                }
                for ext in &mut m.ast.externs {
                    let params = ext.params.iter_mut().map(|p| (&mut p.ty, p.span));
                    for (ty, span) in params.chain([(&mut ext.return_type, ext.span)]) {
                        self.rewrite_type(mid, ty, span, &mut new_structs, &mut new_impls)?;
                    }
                }
                for f in &mut m.ast.functions {
                    self.function.clone_from(&f.name);
                    self.rewrite_fn(mid, f, &mut new_structs, &mut new_impls, &mut new_fns)?;
                }
                for (index, t) in m.ast.tests.iter_mut().enumerate() {
                    self.function = test_name(index);
                    self.has_functions = false;
                    self.rewrite_block(
                        mid,
                        &mut t.body,
                        &mut new_structs,
                        &mut new_impls,
                        &mut new_fns,
                    )?;
                    if self.has_functions {
                        let new = New { structs: &mut new_structs, impls: &mut new_impls, functions: &mut new_fns };
                        self.settle_functions(mid, Scope::Body(&mut t.body), new)?;
                    }
                }
            }

            let pending_enums = std::mem::take(&mut self.pending_enums);
            if new_structs.is_empty()
                && new_impls.is_empty()
                && new_fns.is_empty()
                && pending_enums.is_empty()
            {
                break;
            }
            for (mid, s) in new_structs {
                program.modules[mid].ast.structs.push(s);
            }
            for (mid, e) in pending_enums {
                program.modules[mid].ast.enums.push(e);
            }
            for (mid, imp) in new_impls {
                program.modules[mid].ast.impls.push(imp);
            }
            for (mid, f) in new_fns {
                program.modules[mid].ast.functions.push(f);
            }
        }

        Ok(())
    }

    fn resolve_target_mod(
        &self,
        cur_mod: usize,
        mod_alias: &Option<String>,
        span: Span,
    ) -> Result<usize, CompileError> {
        match mod_alias {
            None => Ok(cur_mod),
            Some(alias) => {
                if let Some(num) = alias.strip_prefix("__m").and_then(|s| s.parse::<usize>().ok()) {
                    return Ok(num);
                }
                self.imports_by_mod[cur_mod]
                    .get(alias)
                    .copied()
                    .ok_or_else(|| {
                        self.err(
                            cur_mod,
                            "E0307",
                            span,
                            format!("unknown imported module '{}'", alias),
                        )
                    })
            }
        }
    }

    fn resolve_target_mod_for_symbol(
        &self,
        cur_mod: usize,
        mod_alias: &Option<String>,
        sym_name: &str,
        is_local: bool,
        span: Span,
    ) -> Result<usize, CompileError> {
        if mod_alias.is_none() && !is_local {
            if let Some(&tid) = self.imported_symbols_by_mod[cur_mod].get(sym_name) {
                return Ok(tid);
            }
        }
        self.resolve_target_mod(cur_mod, mod_alias, span)
    }

    /// Canonicalizes any unqualified local struct/enum type from `caller_mod` so it stays
    /// valid when substituted into a generic template living in a different module!
    fn canonicalize_arg_type(&self, caller_mod: usize, ty: &Type) -> Type {
        match ty {
            Type::Pointer(inner) => Type::Pointer(Box::new(self.canonicalize_arg_type(caller_mod, inner))),
            Type::Slice(inner) => Type::Slice(Box::new(self.canonicalize_arg_type(caller_mod, inner))),
            Type::Fn { params, ret } => Type::Fn {
                params: params.iter().map(|ty| self.canonicalize_arg_type(caller_mod, ty)).collect(),
                ret: Box::new(self.canonicalize_arg_type(caller_mod, ret)),
            },
            Type::Closure { params, ret } => Type::Closure {
                params: params.iter().map(|ty| self.canonicalize_arg_type(caller_mod, ty)).collect(),
                ret: Box::new(self.canonicalize_arg_type(caller_mod, ret)),
            },
            Type::Struct(None, name) => {
                let tid = if self.local_types_by_mod[caller_mod].contains(name) {
                    caller_mod
                } else {
                    self.imported_symbols_by_mod[caller_mod]
                        .get(name)
                        .copied()
                        .unwrap_or(caller_mod)
                };
                Type::Struct(Some(format!("__m{}", tid)), name.clone())
            }
            Type::Struct(Some(alias), name) => {
                if let Some(&tid) = self.imports_by_mod[caller_mod].get(alias) {
                    Type::Struct(Some(format!("__m{}", tid)), name.clone())
                } else {
                    ty.clone()
                }
            }
            Type::Generic(mod_alias, name, args) => {
                let cargs = args
                    .iter()
                    .map(|a| self.canonicalize_arg_type(caller_mod, a))
                    .collect();
                let cmod = match mod_alias {
                    None => {
                        let tid = if self.generics.structs.contains_key(&(caller_mod, name.clone()))
                            || self.generics.enums.contains_key(&(caller_mod, name.clone()))
                        {
                            caller_mod
                        } else {
                            self.imported_symbols_by_mod[caller_mod]
                                .get(name)
                                .copied()
                                .unwrap_or(caller_mod)
                        };
                        Some(format!("__m{}", tid))
                    }
                    Some(alias) => self.imports_by_mod[caller_mod]
                        .get(alias)
                        .map(|tid| format!("__m{}", tid))
                        .or_else(|| Some(alias.clone())),
                };
                Type::Generic(cmod, name.clone(), cargs)
            }
            other => other.clone(),
        }
    }

    fn instantiate_enum(
        &mut self,
        caller_mod: usize,
        mod_alias: &Option<String>,
        name: &str,
        raw_targs: &[Type],
        span: Span,
        new_structs: &mut Vec<(usize, StructDecl)>,
        new_impls: &mut Vec<(usize, ImplDecl)>,
    ) -> Result<(usize, String), CompileError> {
        let is_local = self.generics.enums.contains_key(&(caller_mod, name.to_string()));
        let target_mod =
            self.resolve_target_mod_for_symbol(caller_mod, mod_alias, name, is_local, span)?;
        let Some(tmpl) = self.generics.enums.get(&(target_mod, name.to_string())).cloned() else {
            return Err(self.err(
                caller_mod,
                "E0322",
                span,
                format!("'{}' is not a generic enum", name),
            ));
        };
        if tmpl.type_params.len() != raw_targs.len() {
            return Err(self.err(
                caller_mod,
                "E0322",
                span,
                format!(
                    "enum '{}' expects {} type argument(s), got {}",
                    name,
                    tmpl.type_params.len(),
                    raw_targs.len()
                ),
            ));
        }
        let mut resolved_targs = Vec::with_capacity(raw_targs.len());
        for a in raw_targs {
            let mut ca = self.canonicalize_arg_type(caller_mod, a);
            self.rewrite_type(caller_mod, &mut ca, span, new_structs, new_impls)?;
            resolved_targs.push(ca);
        }
        self.check_bounds(target_mod, &tmpl.bounds, &tmpl.type_params, &resolved_targs, caller_mod, span)?;
        let mangled = mangle_name(name, &resolved_targs);
        if self
            .instantiated_enums
            .insert((target_mod, mangled.clone()))
        {
            self.check_growth(caller_mod, span, name, &mangled)?;
            self.generics.instances.insert((target_mod, mangled.clone()), (name.to_string(), resolved_targs.clone()));
            self.names.add(&mangled, name, &resolved_targs);
            let subst: HashMap<String, Type> = tmpl
                .type_params
                .iter()
                .cloned()
                .zip(resolved_targs.iter().cloned())
                .collect();
            let mut concrete = tmpl.clone();
            concrete.name = mangled.clone();
            concrete.display_name = Some(tmpl.name.clone());
            concrete.type_params.clear();
            for v in &mut concrete.variants {
                if let Some(pt) = &mut v.payload {
                    *pt = subst_type(pt, &subst);
                }
                // `Result<void, E>`: there is nothing to say about success.
                v.payload.take_if(|ty| *ty == Type::Void);
            }
            self.pending_enums.push((target_mod, concrete));
            self.instantiate_impls(target_mod, name, &mangled, &resolved_targs, new_impls);
        }
        Ok((target_mod, mangled))
    }

    fn instantiate_struct(
        &mut self,
        caller_mod: usize,
        mod_alias: &Option<String>,
        name: &str,
        raw_targs: &[Type],
        span: Span,
        new_structs: &mut Vec<(usize, StructDecl)>,
        new_impls: &mut Vec<(usize, ImplDecl)>,
    ) -> Result<(usize, String), CompileError> {
        let is_local = self.generics.structs.contains_key(&(caller_mod, name.to_string()));
        let target_mod =
            self.resolve_target_mod_for_symbol(caller_mod, mod_alias, name, is_local, span)?;
        let Some(tmpl) = self.generics.structs.get(&(target_mod, name.to_string())).cloned() else {
            return Err(self.err(
                caller_mod,
                "E0322",
                span,
                format!("'{}' is not a generic struct", name),
            ));
        };
        if tmpl.type_params.len() != raw_targs.len() {
            return Err(self.err(
                caller_mod,
                "E0322",
                span,
                format!(
                    "struct '{}' expects {} type argument(s), got {}",
                    name,
                    tmpl.type_params.len(),
                    raw_targs.len()
                ),
            ));
        }

        let mut resolved_targs = Vec::with_capacity(raw_targs.len());
        for a in raw_targs {
            let mut ca = self.canonicalize_arg_type(caller_mod, a);
            self.rewrite_type(caller_mod, &mut ca, span, new_structs, new_impls)?;
            resolved_targs.push(ca);
        }
        self.check_bounds(target_mod, &tmpl.bounds, &tmpl.type_params, &resolved_targs, caller_mod, span)?;

        let mangled = mangle_name(name, &resolved_targs);
        if self
            .instantiated_structs
            .insert((target_mod, mangled.clone()))
        {
            self.check_growth(caller_mod, span, name, &mangled)?;
            self.generics.instances.insert((target_mod, mangled.clone()), (name.to_string(), resolved_targs.clone()));
            self.names.add(&mangled, name, &resolved_targs);
            let subst: HashMap<String, Type> = tmpl
                .type_params
                .iter()
                .cloned()
                .zip(resolved_targs.iter().cloned())
                .collect();

            let mut concrete = tmpl.clone();
            concrete.name = mangled.clone();
            concrete.type_params.clear();
            concrete.used_at = Some((caller_mod, span));
            for f in &mut concrete.fields {
                f.is_buffer = matches!(&f.ty, Type::Pointer(elem)
                    if matches!(&**elem, Type::Struct(None, name) if subst.contains_key(name)));
                f.ty = subst_type(&f.ty, &subst);
            }
            new_structs.push((target_mod, concrete));

            self.instantiate_impls(target_mod, name, &mangled, &resolved_targs, new_impls);
        }
        Ok((target_mod, mangled))
    }

    /// The methods of a generic struct or enum for one set of type arguments.
    fn instantiate_impls(
        &self,
        module: usize,
        name: &str,
        mangled: &str,
        args: &[Type],
        new_impls: &mut Vec<(usize, ImplDecl)>,
    ) {
        for imp in self.impl_templates.get(&(module, name.to_string())).into_iter().flatten() {
            if imp.type_params.len() != args.len() {
                continue;
            }
            let subst = imp.type_params.iter().cloned().zip(args.iter().cloned()).collect();
            let mut concrete = imp.clone();
            concrete.type_params.clear();
            concrete.struct_name = mangled.to_string();
            concrete.struct_type_args.clear();
            for method in &mut concrete.methods {
                let generic = method.return_type != Type::Void;
                subst_fn(method, &subst);
                if generic && method.return_type == Type::Void {
                    super::no_value::return_nothing(&mut method.body);
                }
                for param in &mut method.params {
                    replace_self_generic(&mut param.ty, name, mangled);
                }
                replace_self_generic(&mut method.return_type, name, mangled);
            }
            // `unwrap_or(own fallback: void)` makes no sense.
            concrete.methods.retain(|m| m.params.iter().all(|p| p.ty != Type::Void));
            new_impls.push((module, concrete));
        }
    }

    fn is_generic_fn(&self, module: usize, name: &str) -> bool {
        let imported = self.imported_symbols_by_mod[module].get(name).copied();
        [Some(module), imported].into_iter().flatten().any(|m| self.generics.functions.contains_key(&(m, name.to_string())))
    }

    fn instantiate_fn(
        &mut self,
        caller_mod: usize,
        mod_alias: &Option<String>,
        name: &str,
        raw_targs: &[Type],
        span: Span,
        new_structs: &mut Vec<(usize, StructDecl)>,
        new_impls: &mut Vec<(usize, ImplDecl)>,
        new_fns: &mut Vec<(usize, FunctionDecl)>,
    ) -> Result<(usize, String), CompileError> {
        let is_local = self.generics.functions.contains_key(&(caller_mod, name.to_string()));
        let target_mod =
            self.resolve_target_mod_for_symbol(caller_mod, mod_alias, name, is_local, span)?;
        let Some(tmpl) = self.generics.functions.get(&(target_mod, name.to_string())).cloned() else {
            return Err(self.err(
                caller_mod,
                "E0322",
                span,
                format!("'{}' is not a generic function", name),
            ));
        };
        if tmpl.type_params.len() != raw_targs.len() {
            return Err(self.err(
                caller_mod,
                "E0322",
                span,
                format!(
                    "function '{}' expects {} type argument(s), got {}",
                    name,
                    tmpl.type_params.len(),
                    raw_targs.len()
                ),
            ));
        }

        let mut resolved_targs = Vec::with_capacity(raw_targs.len());
        for a in raw_targs {
            let mut ca = self.canonicalize_arg_type(caller_mod, a);
            self.rewrite_type(caller_mod, &mut ca, span, new_structs, new_impls)?;
            resolved_targs.push(ca);
        }
        self.check_bounds(target_mod, &tmpl.bounds, &tmpl.type_params, &resolved_targs, caller_mod, span)?;

        let mangled = mangle_name(name, &resolved_targs);
        if self.generics.expanded.insert((target_mod, mangled.clone())) {
            self.check_growth(caller_mod, span, name, &mangled)?;
            self.names.add(&mangled, name, &resolved_targs);
            let subst: HashMap<String, Type> = tmpl
                .type_params
                .iter()
                .cloned()
                .zip(resolved_targs.iter().cloned())
                .collect();
            let mut cf = tmpl.clone();
            cf.name = mangled.clone();
            cf.type_params.clear();
            subst_fn(&mut cf, &subst);
            new_fns.push((target_mod, cf));
        }
        Ok((target_mod, mangled))
    }

    pub(super) fn rewrite_type(
        &mut self,
        cur_mod: usize,
        ty: &mut Type,
        span: Span,
        new_structs: &mut Vec<(usize, StructDecl)>,
        new_impls: &mut Vec<(usize, ImplDecl)>,
    ) -> Result<(), CompileError> {
        match ty {
            Type::Pointer(inner) | Type::Slice(inner) => {
                self.rewrite_type(cur_mod, inner, span, new_structs, new_impls)
            }
            Type::Fn { params, ret } => {
                for p in params {
                    self.rewrite_type(cur_mod, p, span, new_structs, new_impls)?;
                }
                self.rewrite_type(cur_mod, ret, span, new_structs, new_impls)
            }
            Type::Closure { params, ret } => {
                let mut all = Vec::with_capacity(params.len() + 1);
                for part in params.iter().chain([&**ret]) {
                    let mut part = self.canonicalize_arg_type(cur_mod, part);
                    self.rewrite_type(cur_mod, &mut part, span, new_structs, new_impls)?;
                    all.push(part);
                }
                let ret = all.pop().expect("the result");
                *ty = self.closure_enum(&all, &ret);
                Ok(())
            }
            Type::Generic(mod_alias, name, args) => {
                let mod_clone = mod_alias.clone();
                let name_clone = name.clone();
                let args_clone = args.clone();
                let is_enum_local = self
                    .generics
                    .enums
                    .contains_key(&(cur_mod, name_clone.clone()));
                let is_enum_imported = mod_alias.is_none()
                    && self
                        .imported_symbols_by_mod
                        .get(cur_mod)
                        .and_then(|m| m.get(&name_clone))
                        .map(|tid| self.generics.enums.contains_key(&(*tid, name_clone.clone())))
                        .unwrap_or(false);
                let is_enum_alias_imported = mod_alias
                    .as_ref()
                    .and_then(|alias| {
                        if let Some(tid) = alias.strip_prefix("__m").and_then(|s| s.parse::<usize>().ok()) {
                            Some(tid)
                        } else {
                            self.imports_by_mod
                                .get(cur_mod)
                                .and_then(|m| m.get(alias))
                                .copied()
                        }
                    })
                    .map(|tid| self.generics.enums.contains_key(&(tid, name_clone.clone())))
                    .unwrap_or(false);
                if is_enum_local || is_enum_imported || is_enum_alias_imported {
                    let (target_mod, mangled) = self.instantiate_enum(
                        cur_mod,
                        &mod_clone,
                        &name_clone,
                        &args_clone,
                        span,
                        new_structs,
                        new_impls,
                    )?;
                    let display = self
                        .generics
                    .enums
                        .get(&(target_mod, name_clone.clone()))
                        .map(|e| e.name.clone())
                        .unwrap_or_else(|| name_clone.clone());
                    *ty = Type::Enum(
                        format!("m{}::{}", target_mod, mangled),
                        display,
                    );
                    return Ok(());
                }
                let (target_mod, mangled) = self.instantiate_struct(
                    cur_mod,
                    &mod_clone,
                    &name_clone,
                    &args_clone,
                    span,
                    new_structs,
                    new_impls,
                )?;
                let resolved_mod = if mod_clone.is_none() && target_mod != cur_mod {
                    Some(format!("__m{}", target_mod))
                } else {
                    mod_clone
                };
                *ty = Type::Struct(resolved_mod, mangled);
                Ok(())
            }
            _ => Ok(()),
        }
    }

    /// `self.function` is the name that the function has for the checker.
    fn rewrite_fn(
        &mut self,
        cur_mod: usize,
        f: &mut FunctionDecl,
        new_structs: &mut Vec<(usize, StructDecl)>,
        new_impls: &mut Vec<(usize, ImplDecl)>,
        new_fns: &mut Vec<(usize, FunctionDecl)>,
    ) -> Result<(), CompileError> {
        self.has_functions = false;
        for p in &mut f.params {
            self.rewrite_type(cur_mod, &mut p.ty, p.span, new_structs, new_impls)?;
            if let Some(value) = &mut p.default {
                self.rewrite_expr(cur_mod, value, new_structs, new_impls, new_fns)?;
            }
        }
        self.rewrite_type(cur_mod, &mut f.return_type, f.span, new_structs, new_impls)?;
        for c in &mut f.requires {
            self.rewrite_expr(cur_mod, &mut c.expr, new_structs, new_impls, new_fns)?;
        }
        for c in &mut f.ensures {
            self.rewrite_expr(cur_mod, &mut c.expr, new_structs, new_impls, new_fns)?;
        }
        self.rewrite_block(cur_mod, &mut f.body, new_structs, new_impls, new_fns)?;
        if self.has_functions {
            let new = New { structs: new_structs, impls: new_impls, functions: new_fns };
            self.settle_functions(cur_mod, Scope::Function(f), new)?;
        }
        Ok(())
    }

    fn rewrite_block(
        &mut self,
        cur_mod: usize,
        block: &mut Block,
        new_structs: &mut Vec<(usize, StructDecl)>,
        new_impls: &mut Vec<(usize, ImplDecl)>,
        new_fns: &mut Vec<(usize, FunctionDecl)>,
    ) -> Result<(), CompileError> {
        for s in &mut block.stmts {
            self.rewrite_stmt(cur_mod, s, new_structs, new_impls, new_fns)?;
        }
        Ok(())
    }

    fn rewrite_stmt(
        &mut self,
        cur_mod: usize,
        stmt: &mut Stmt,
        new_structs: &mut Vec<(usize, StructDecl)>,
        new_impls: &mut Vec<(usize, ImplDecl)>,
        new_fns: &mut Vec<(usize, FunctionDecl)>,
    ) -> Result<(), CompileError> {
        match stmt {
            Stmt::Let { ty, init, span, .. } => {
                if let Some(t) = ty {
                    self.rewrite_type(cur_mod, t, *span, new_structs, new_impls)?;
                }
                self.rewrite_expr(cur_mod, init, new_structs, new_impls, new_fns)
            }
            Stmt::Assign { target, value, .. } => {
                match target {
                    AssignTarget::Var(_) => {}
                    AssignTarget::Index { base, index } => {
                        self.rewrite_expr(cur_mod, base, new_structs, new_impls, new_fns)?;
                        self.rewrite_expr(cur_mod, index, new_structs, new_impls, new_fns)?;
                    }
                    AssignTarget::Field { base, .. } => {
                        self.rewrite_expr(cur_mod, base, new_structs, new_impls, new_fns)?;
                    }
                }
                self.rewrite_expr(cur_mod, value, new_structs, new_impls, new_fns)
            }
            Stmt::Expr { expr, .. } | Stmt::Prove { cond: expr, .. } | Stmt::Yield { value: expr, .. } => {
                self.rewrite_expr(cur_mod, expr, new_structs, new_impls, new_fns)
            }
            Stmt::If {
                cond,
                then_block,
                else_branch,
                ..
            } => {
                self.rewrite_expr(cur_mod, cond, new_structs, new_impls, new_fns)?;
                self.rewrite_block(cur_mod, then_block, new_structs, new_impls, new_fns)?;
                match else_branch {
                    Some(ElseBranch::Else(b)) => {
                        self.rewrite_block(cur_mod, b, new_structs, new_impls, new_fns)?;
                    }
                    Some(ElseBranch::ElseIf(s)) => {
                        self.rewrite_stmt(cur_mod, s, new_structs, new_impls, new_fns)?;
                    }
                    None => {}
                }
                Ok(())
            }
            Stmt::Match { scrutinee, arms, .. } => {
                self.rewrite_expr(cur_mod, scrutinee, new_structs, new_impls, new_fns)?;
                for arm in arms {
                    for pe in arm.pattern.exprs_mut() {
                        self.rewrite_expr(cur_mod, pe, new_structs, new_impls, new_fns)?;
                    }
                    self.rewrite_block(cur_mod, &mut arm.body, new_structs, new_impls, new_fns)?;
                }
                Ok(())
            }
            Stmt::While {
                cond,
                invariants,
                body,
                ..
            } => {
                self.rewrite_expr(cur_mod, cond, new_structs, new_impls, new_fns)?;
                for inv in invariants {
                    self.rewrite_expr(cur_mod, &mut inv.expr, new_structs, new_impls, new_fns)?;
                }
                self.rewrite_block(cur_mod, body, new_structs, new_impls, new_fns)
            }
            Stmt::For {
                init,
                cond,
                step,
                invariants,
                body,
                ..
            } => {
                if let Some(i) = init {
                    self.rewrite_stmt(cur_mod, i, new_structs, new_impls, new_fns)?;
                }
                if let Some(c) = cond {
                    self.rewrite_expr(cur_mod, c, new_structs, new_impls, new_fns)?;
                }
                if let Some(s) = step {
                    self.rewrite_stmt(cur_mod, s, new_structs, new_impls, new_fns)?;
                }
                for inv in invariants {
                    self.rewrite_expr(cur_mod, &mut inv.expr, new_structs, new_impls, new_fns)?;
                }
                self.rewrite_block(cur_mod, body, new_structs, new_impls, new_fns)
            }
            Stmt::ForRange {
                start,
                end,
                invariants,
                body,
                ..
            } => {
                self.rewrite_expr(cur_mod, start, new_structs, new_impls, new_fns)?;
                self.rewrite_expr(cur_mod, end, new_structs, new_impls, new_fns)?;
                for inv in invariants {
                    self.rewrite_expr(cur_mod, &mut inv.expr, new_structs, new_impls, new_fns)?;
                }
                self.rewrite_block(cur_mod, body, new_structs, new_impls, new_fns)
            }
            Stmt::ForIn {
                iter,
                invariants,
                body,
                ..
            } => {
                self.rewrite_expr(cur_mod, iter, new_structs, new_impls, new_fns)?;
                for inv in invariants {
                    self.rewrite_expr(cur_mod, &mut inv.expr, new_structs, new_impls, new_fns)?;
                }
                self.rewrite_block(cur_mod, body, new_structs, new_impls, new_fns)
            }
            Stmt::Return { value, .. } => {
                if let Some(v) = value {
                    self.rewrite_expr(cur_mod, v, new_structs, new_impls, new_fns)?;
                }
                Ok(())
            }
            Stmt::Defer { stmt: inner, .. } => {
                self.rewrite_stmt(cur_mod, inner, new_structs, new_impls, new_fns)
            }
            Stmt::Arena { body, .. } | Stmt::Block(body) => {
                self.rewrite_block(cur_mod, body, new_structs, new_impls, new_fns)
            }
            Stmt::Break { .. } | Stmt::Continue { .. } => Ok(()),
        }
    }

    fn rewrite_expr(
        &mut self,
        cur_mod: usize,
        expr: &mut Expr,
        new_structs: &mut Vec<(usize, StructDecl)>,
        new_impls: &mut Vec<(usize, ImplDecl)>,
        new_fns: &mut Vec<(usize, FunctionDecl)>,
    ) -> Result<(), CompileError> {
        let span = expr.span;
        match &mut expr.kind {
            ExprKind::Unary { expr: i, .. } | ExprKind::Move(i) | ExprKind::Try(i) => {
                self.rewrite_expr(cur_mod, i, new_structs, new_impls, new_fns)
            }
            ExprKind::Value(stmt) => self.rewrite_stmt(cur_mod, stmt, new_structs, new_impls, new_fns),
            ExprKind::Function { .. } => {
                // See `settle_functions`, which needs all names around it.
                self.has_functions = true;
                Ok(())
            }
            ExprKind::CallValue { callee, args } => {
                self.rewrite_expr(cur_mod, callee, new_structs, new_impls, new_fns)?;
                for a in args {
                    self.rewrite_expr(cur_mod, a, new_structs, new_impls, new_fns)?;
                }
                Ok(())
            }
            ExprKind::Range { base, start, end } => {
                self.rewrite_expr(cur_mod, base, new_structs, new_impls, new_fns)?;
                for bound in start.iter_mut().chain(end) {
                    self.rewrite_expr(cur_mod, bound, new_structs, new_impls, new_fns)?;
                }
                Ok(())
            }
            ExprKind::Binary { lhs, rhs, .. } | ExprKind::Index { base: lhs, index: rhs } => {
                self.rewrite_expr(cur_mod, lhs, new_structs, new_impls, new_fns)?;
                self.rewrite_expr(cur_mod, rhs, new_structs, new_impls, new_fns)
            }
            ExprKind::Cast { expr: i, target_ty } => {
                self.rewrite_expr(cur_mod, i, new_structs, new_impls, new_fns)?;
                self.rewrite_type(cur_mod, target_ty, span, new_structs, new_impls)
            }
            ExprKind::FieldAccess { base, .. } => {
                self.rewrite_expr(cur_mod, base, new_structs, new_impls, new_fns)
            }
            ExprKind::NewArray { elem_ty, len } => {
                self.rewrite_type(cur_mod, elem_ty, span, new_structs, new_impls)?;
                self.rewrite_expr(cur_mod, len, new_structs, new_impls, new_fns)
            }
            ExprKind::MakeSlice { elem_ty, lens } => {
                self.rewrite_type(cur_mod, elem_ty, span, new_structs, new_impls)?;
                lens.iter_mut().try_for_each(|len| self.rewrite_expr(cur_mod, len, new_structs, new_impls, new_fns))
            }
            ExprKind::ArrayLit { elems } => {
                for e in elems {
                    self.rewrite_expr(cur_mod, e, new_structs, new_impls, new_fns)?;
                }
                Ok(())
            }
            ExprKind::FormatStr { parts } => {
                for p in parts {
                    if let FmtPart::Expr(e, _) = p {
                        self.rewrite_expr(cur_mod, e, new_structs, new_impls, new_fns)?;
                    }
                }
                Ok(())
            }
            ExprKind::NewStruct {
                module,
                name,
                type_args,
                fields,
                ..
            } => {
                for (_, fe, _) in fields {
                    self.rewrite_expr(cur_mod, fe, new_structs, new_impls, new_fns)?;
                }
                self.take_inferred(cur_mod, span, type_args);
                if !type_args.is_empty() {
                    let (target_mod, mangled) = self.instantiate_struct(
                        cur_mod,
                        module,
                        name,
                        type_args,
                        span,
                        new_structs,
                        new_impls,
                    )?;
                    if module.is_none() && target_mod != cur_mod {
                        *module = Some(format!("__m{}", target_mod));
                    }
                    *name = mangled;
                    type_args.clear();
                }
                Ok(())
            }
            ExprKind::Call {
                module,
                name,
                type_args,
                args,
            } => {
                for a in args {
                    self.rewrite_expr(cur_mod, a, new_structs, new_impls, new_fns)?;
                }
                self.take_inferred(cur_mod, span, type_args);
                if module.is_none() && name == "size_of" && !self.is_generic_fn(cur_mod, name) {
                    // The checker answers it.
                    for ty in type_args {
                        self.rewrite_type(cur_mod, ty, span, new_structs, new_impls)?;
                    }
                } else if !type_args.is_empty() {
                    let (target_mod, mangled) = self.instantiate_fn(
                        cur_mod,
                        module,
                        name,
                        type_args,
                        span,
                        new_structs,
                        new_impls,
                        new_fns,
                    )?;
                    if module.is_none() && target_mod != cur_mod {
                        *module = Some(format!("__m{}", target_mod));
                    }
                    *name = mangled;
                    type_args.clear();
                }
                Ok(())
            }
            ExprKind::MethodCall {
                base,
                name,
                type_args,
                args,
            } => {
                self.rewrite_expr(cur_mod, base, new_structs, new_impls, new_fns)?;
                for a in args {
                    self.rewrite_expr(cur_mod, a, new_structs, new_impls, new_fns)?;
                }
                self.take_inferred(cur_mod, span, type_args);
                // Check if `base` is an imported module alias calling a generic function `mod.fn<T>(...)`
                if !type_args.is_empty() {
                    if let ExprKind::Var(alias) = &base.kind {
                        if self.imports_by_mod[cur_mod].contains_key(alias) {
                            let (_, mangled) = self.instantiate_fn(
                                cur_mod,
                                &Some(alias.clone()),
                                name,
                                type_args,
                                span,
                                new_structs,
                                new_impls,
                                new_fns,
                            )?;
                            *name = mangled;
                            type_args.clear();
                        } else {
                            // `Option.Some(1)`, whose type the checker found.
                            let (target, mangled) = self.instantiate_enum(
                                cur_mod, &None, alias, type_args, span, new_structs, new_impls,
                            )?;
                            let module = Expr { kind: ExprKind::Var(format!("__m{target}")), span };
                            base.kind = ExprKind::FieldAccess { base: Box::new(module), field: mangled };
                            type_args.clear();
                        }
                    }
                }
                Ok(())
            }
            ExprKind::IntLit(_)
            | ExprKind::FloatLit(_)
            | ExprKind::BoolLit(_)
            | ExprKind::StrLit(_)
            | ExprKind::NullLit
            | ExprKind::Var(_) => Ok(()),
        }
    }
}

fn method_name(owner: &str, method: &str) -> String {
    format!("__impl_{owner}__{method}")
}

fn lower_concrete_impls(program: &mut Program) {
    for m in &mut program.modules {
        let impls = std::mem::take(&mut m.ast.impls);
        for imp in impls {
            let is_enum = m.ast.enums.iter().any(|e| e.name == imp.struct_name);
            for mut meth in imp.methods {
                // An enum is a value, so its methods get it instead of its address.
                for param in meth.params.iter_mut().filter(|p| is_enum && p.name == "self") {
                    if let Type::Pointer(value) = &param.ty {
                        param.ty = (**value).clone();
                    }
                }
                meth.name = method_name(&imp.struct_name, &meth.name);
                m.ast.functions.push(meth);
            }
        }
    }
}

pub(crate) fn mangle_name(base: &str, args: &[Type]) -> String {
    let mut out = base.to_string();
    for a in args {
        out.push_str("__");
        out.push_str(&mangle_type(a));
    }
    out
}

pub(super) fn mangle_type(ty: &Type) -> String {
    match ty {
        Type::Int => "int".to_string(),
        Type::U8 => "u8".to_string(),
        Type::Float => "float".to_string(),
        Type::Bool => "bool".to_string(),
        Type::Str => "str".to_string(),
        Type::Ptr => "ptr".to_string(),
        Type::Void => "void".to_string(),
        Type::Narrow(n) => n.name().to_string(),
        Type::F32 => "f32".to_string(),
        Type::Null => "null".to_string(),
        Type::Pointer(inner) => format!("ptr_{}", mangle_type(inner)),
        Type::Slice(inner) => format!("slice_{}", mangle_type(inner)),
        Type::Struct(Some(m), n) => format!("{}_{}", m, n),
        Type::Struct(None, n) => n.clone(),
        // The display name omits both module and payload arguments. Using
        // it here would alias, for example, Opt<Opt<int>> and Opt<Opt<bool>>.
        Type::Enum(key, _) => format!("enum_{}", key.replace("::", "_")),
        Type::Fn { params, ret } | Type::Closure { params, ret } => {
            let mut out = if matches!(ty, Type::Fn { .. }) { "fn" } else { "closure" }.to_string();
            for p in params {
                out.push('_');
                out.push_str(&mangle_type(p));
            }
            out.push_str("_ret_");
            out.push_str(&mangle_type(ret));
            out
        }
        Type::Generic(_, n, args) => mangle_name(n, args),
    }
}

pub(crate) fn subst_type(ty: &Type, map: &HashMap<String, Type>) -> Type {
    match ty {
        Type::Struct(None, name) => map.get(name).cloned().unwrap_or_else(|| ty.clone()),
        Type::Pointer(inner) => Type::Pointer(Box::new(subst_type(inner, map))),
        Type::Slice(inner) => Type::Slice(Box::new(subst_type(inner, map))),
        Type::Fn { params, ret } => Type::Fn {
            params: params.iter().map(|p| subst_type(p, map)).collect(),
            ret: Box::new(subst_type(ret, map)),
        },
        Type::Closure { params, ret } => Type::Closure {
            params: params.iter().map(|p| subst_type(p, map)).collect(),
            ret: Box::new(subst_type(ret, map)),
        },
        Type::Generic(m, name, args) => Type::Generic(
            m.clone(),
            name.clone(),
            args.iter().map(|a| subst_type(a, map)).collect(),
        ),
        other => other.clone(),
    }
}

fn replace_self_generic(ty: &mut Type, orig: &str, mangled: &str) {
    match ty {
        Type::Pointer(inner) | Type::Slice(inner) => replace_self_generic(inner, orig, mangled),
        Type::Generic(None, name, _) if name == orig => {
            *ty = Type::Struct(None, mangled.to_string());
        }
        _ => {}
    }
}

fn subst_fn(f: &mut FunctionDecl, map: &HashMap<String, Type>) {
    for p in &mut f.params {
        p.ty = subst_type(&p.ty, map);
    }
    f.return_type = subst_type(&f.return_type, map);
    for c in &mut f.requires {
        subst_expr(&mut c.expr, map);
    }
    for c in &mut f.ensures {
        subst_expr(&mut c.expr, map);
    }
    subst_block(&mut f.body, map);
}

fn subst_block(block: &mut Block, map: &HashMap<String, Type>) {
    for s in &mut block.stmts {
        subst_stmt(s, map);
    }
}

fn subst_stmt(stmt: &mut Stmt, map: &HashMap<String, Type>) {
    match stmt {
        Stmt::Let { ty, init, .. } => {
            if let Some(t) = ty {
                *t = subst_type(t, map);
            }
            subst_expr(init, map);
        }
        Stmt::Assign { target, value, .. } => {
            match target {
                AssignTarget::Var(_) => {}
                AssignTarget::Index { base, index } => {
                    subst_expr(base, map);
                    subst_expr(index, map);
                }
                AssignTarget::Field { base, .. } => subst_expr(base, map),
            }
            subst_expr(value, map);
        }
        Stmt::Expr { expr, .. } | Stmt::Prove { cond: expr, .. } | Stmt::Yield { value: expr, .. } => subst_expr(expr, map),
        Stmt::If {
            cond,
            then_block,
            else_branch,
            ..
        } => {
            subst_expr(cond, map);
            subst_block(then_block, map);
            match else_branch {
                Some(ElseBranch::Else(b)) => subst_block(b, map),
                Some(ElseBranch::ElseIf(s)) => subst_stmt(s, map),
                None => {}
            }
        }
        Stmt::Match { scrutinee, arms, .. } => {
            subst_expr(scrutinee, map);
            for arm in arms {
                for pe in arm.pattern.exprs_mut() {
                    subst_expr(pe, map);
                }
                subst_block(&mut arm.body, map);
            }
        }
        Stmt::While {
            cond,
            invariants,
            body,
            ..
        } => {
            subst_expr(cond, map);
            for inv in invariants {
                subst_expr(&mut inv.expr, map);
            }
            subst_block(body, map);
        }
        Stmt::For {
            init,
            cond,
            step,
            invariants,
            body,
            ..
        } => {
            if let Some(i) = init {
                subst_stmt(i, map);
            }
            if let Some(c) = cond {
                subst_expr(c, map);
            }
            if let Some(s) = step {
                subst_stmt(s, map);
            }
            for inv in invariants {
                subst_expr(&mut inv.expr, map);
            }
            subst_block(body, map);
        }
        Stmt::ForRange {
            start,
            end,
            invariants,
            body,
            ..
        } => {
            subst_expr(start, map);
            subst_expr(end, map);
            for inv in invariants {
                subst_expr(&mut inv.expr, map);
            }
            subst_block(body, map);
        }
        Stmt::ForIn {
            iter,
            invariants,
            body,
            ..
        } => {
            subst_expr(iter, map);
            for inv in invariants {
                subst_expr(&mut inv.expr, map);
            }
            subst_block(body, map);
        }
        Stmt::Return { value, .. } => {
            if let Some(v) = value {
                subst_expr(v, map);
            }
        }
        Stmt::Defer { stmt: inner, .. } => subst_stmt(inner, map),
        Stmt::Arena { body, .. } | Stmt::Block(body) => subst_block(body, map),
        Stmt::Break { .. } | Stmt::Continue { .. } => {}
    }
}

fn subst_expr(expr: &mut Expr, map: &HashMap<String, Type>) {
    match &mut expr.kind {
        ExprKind::Unary { expr: i, .. } | ExprKind::Move(i) | ExprKind::Try(i) => subst_expr(i, map),
        ExprKind::Value(stmt) => subst_stmt(stmt, map),
        ExprKind::Function { function, .. } => subst_fn(function, map),
        ExprKind::CallValue { callee, args } => {
            subst_expr(callee, map);
            for a in args {
                subst_expr(a, map);
            }
        }
        ExprKind::Range { base, start, end } => {
            subst_expr(base, map);
            start.iter_mut().chain(end).for_each(|bound| subst_expr(bound, map));
        }
        ExprKind::Binary { lhs, rhs, .. } | ExprKind::Index { base: lhs, index: rhs } => {
            subst_expr(lhs, map);
            subst_expr(rhs, map);
        }
        ExprKind::Cast { expr: i, target_ty } => {
            subst_expr(i, map);
            *target_ty = subst_type(target_ty, map);
        }
        ExprKind::FieldAccess { base, .. } => subst_expr(base, map),
        ExprKind::NewArray { elem_ty, len } => {
            *elem_ty = subst_type(elem_ty, map);
            subst_expr(len, map);
        }
        ExprKind::MakeSlice { elem_ty, lens } => {
            *elem_ty = subst_type(elem_ty, map);
            lens.iter_mut().for_each(|len| subst_expr(len, map));
        }
        ExprKind::ArrayLit { elems } => {
            for e in elems {
                subst_expr(e, map);
            }
        }
        ExprKind::FormatStr { parts } => {
            for p in parts {
                if let FmtPart::Expr(e, _) = p {
                    subst_expr(e, map);
                }
            }
        }
        ExprKind::NewStruct {
            type_args, fields, ..
        } => {
            for ta in type_args {
                *ta = subst_type(ta, map);
            }
            for (_, fe, _) in fields {
                subst_expr(fe, map);
            }
        }
        ExprKind::Call {
            type_args, args, ..
        } => {
            for ta in type_args {
                *ta = subst_type(ta, map);
            }
            for a in args {
                subst_expr(a, map);
            }
        }
        ExprKind::MethodCall {
            base,
            type_args,
            args,
            ..
        } => {
            subst_expr(base, map);
            for ta in type_args {
                *ta = subst_type(ta, map);
            }
            for a in args {
                subst_expr(a, map);
            }
        }
        ExprKind::IntLit(_)
        | ExprKind::FloatLit(_)
        | ExprKind::BoolLit(_)
        | ExprKind::StrLit(_)
        | ExprKind::NullLit
        | ExprKind::Var(_) => {}
    }
}
