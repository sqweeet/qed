//! Calls on the name of a type: the constructor of a variant,
//! `Shape.Circle(1.5)`, and methods without `self`, `Point.origin()`.
use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::*;
use crate::sema::FuncSig;
use crate::syntax::ast::*;

use super::FnChecker;

impl<'a> FnChecker<'a> {
    pub(super) fn check_type_call(
        &mut self,
        base: &Expr,
        name: &str,
        args: &[Expr],
        span: Span,
    ) -> Result<Option<TExpr>, CompileError> {
        let Some((modules, owner)) = self.type_name(base) else { return Ok(None) };
        let key = |module: &usize| (*module, owner.to_string());
        let def = modules.iter().find_map(|module| self.enums.get(&key(module))).cloned();
        let has_variant = def.as_ref().is_some_and(|def| def.variants.iter().any(|(n, _)| n == name));
        if let Some(sig) = modules.iter().find_map(|module| self.method(*module, owner, name)).filter(|_| !has_variant) {
            if sig.params.first().is_some_and(|(param, _)| param == "self") {
                return Err(self
                    .err("E0317", span, format!("method '{owner}.{name}' needs an object"))
                    .with_hint(format!("call it on a value of type '{owner}'")));
            }
            let args = self.check_args(&format!("{owner}.{name}"), sig, None, args, span)?;
            return Ok(Some(call(sig, args, span)));
        }
        if let Some(def) = def.filter(|def| def.is_data) {
            if args.len() > 1 {
                let message = format!("variant '{owner}.{name}' accepts at most one payload argument, got {}", args.len());
                return Err(self.err("E0318", span, message));
            }
            let ty = Type::Enum(def.canonical_key.clone(), def.display_name.clone());
            return self.build_data_enum_ctor(&def, ty, name, args.first(), span).map(Some);
        }
        self.check_generic_variant(owner, name, args.first(), span)?;
        let is_struct = modules.iter().any(|module| self.struct_exists.contains_key(&key(module)));
        if is_struct {
            return Err(self.err("E0317", span, format!("struct '{owner}' has no method '{name}'")));
        }
        Ok(None)
    }

    /// Where a type of this name may be declared. None if it is a variable or a
    /// module.
    fn type_name<'e>(&self, base: &'e Expr) -> Option<(Vec<usize>, &'e str)> {
        match &base.kind {
            ExprKind::Var(name) => {
                if self.lookup_var(name).is_some() || self.module.imports.contains_key(name) {
                    return None;
                }
                let imported = self.module.imported_symbols.get(name).map(|(module, _)| *module);
                Some((std::iter::once(self.module.id).chain(imported).collect(), name))
            }
            ExprKind::FieldAccess { base, field } => {
                let ExprKind::Var(alias) = &base.kind else { return None };
                if self.lookup_var(alias).is_some() {
                    return None;
                }
                let module = self.module_of(alias)?;
                let known = |name: &String| (module, name.clone());
                let is_type = self.enums.contains_key(&known(field)) || self.struct_exists.contains_key(&known(field));
                is_type.then(|| (vec![module], field.as_str()))
            }
            _ => None,
        }
    }

    fn method(&self, module: usize, owner: &str, name: &str) -> Option<&'a FuncSig> {
        self.sigs.get(module)?.get(&format!("__impl_{owner}__{name}"))
    }
}

pub(super) fn call(sig: &FuncSig, args: Vec<TExpr>, span: Span) -> TExpr {
    TExpr {
        kind: TExprKind::Call {
            target_sym: sig.sym_name.clone(),
            callee_key: sig.key.clone(),
            args,
            ret_is_i32: sig.ret_is_i32,
            by_index: false,
            runtime_requires: Vec::new(),
        },
        ty: sig.return_type.clone(),
        span,
    }
}
