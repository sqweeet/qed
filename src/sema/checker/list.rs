//! Methods of slices and of `Vec` that are functions of the standard library:
//! `items.sort()` is `sort.sort(items)` from `std.sort`.
use crate::diagnostics::{CompileError, Span};
use crate::sema::infer::{module_id, to_source, Bindings, Method};
use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::{Expr, FunctionDecl, Type};
use crate::syntax::loader::Library;

use super::generic::PENDING;
use super::typecall::call;
use super::FnChecker;

/// What a method asks of the elements.
#[derive(Clone, Copy, PartialEq)]
enum Needs {
    Nothing,
    Numbers,
    Text,
}

/// The name of the method, its elements, and the function for a slice and for
/// a `Vec`.
const METHODS: [(&str, Needs, &str, &str); 21] = [
    ("sort", Needs::Text, "sort_string_slice", "sort_strings"),
    ("sort", Needs::Numbers, "sort", "sort_vec"),
    ("sort_by", Needs::Nothing, "sort_by", "sort_vec_by"),
    ("sort_by_key", Needs::Nothing, "sort_by_key", "sort_vec_by_key"),
    ("contains", Needs::Nothing, "contains", "contains"),
    ("index_of", Needs::Nothing, "index_of", "index_of"),
    ("reverse", Needs::Nothing, "reverse", ""),
    ("min", Needs::Numbers, "min", "min_vec"),
    ("max", Needs::Numbers, "max", "max_vec"),
    ("is_sorted", Needs::Numbers, "is_sorted", ""),
    ("binary_search", Needs::Numbers, "binary_search", "binary_search_vec"),
    ("lower_bound", Needs::Numbers, "lower_bound", "lower_bound_vec"),
    ("join", Needs::Text, "join_slice", "join"),
    ("each", Needs::Nothing, "each", "each_vec"),
    ("map", Needs::Nothing, "map", "map_vec"),
    ("filter", Needs::Nothing, "filter", "filter_vec"),
    ("fold", Needs::Nothing, "fold", "fold_vec"),
    ("find_index", Needs::Nothing, "find_index", "find_index_vec"),
    ("any", Needs::Nothing, "any", "any_vec"),
    ("all", Needs::Nothing, "all", "all_vec"),
    ("count", Needs::Nothing, "count", "count_vec"),
];

/// The methods that live in `std.list`.
const EACH: [&str; 8] = ["each", "map", "filter", "fold", "find_index", "any", "all", "count"];

impl FnChecker<'_> {
    pub(super) fn check_list_method(
        &mut self,
        list: TExpr,
        name: &str,
        args: &[Expr],
        span: Span,
    ) -> Result<TExpr, CompileError> {
        let (elem, vec_module) = match &list.ty {
            Type::Slice(elem) => (elem.as_ref().clone(), None),
            ty => (self.vec_layout(ty).expect("a slice or a Vec").elem, vec_module(ty)),
        };
        let named: Vec<_> = METHODS
            .iter()
            .filter(|(method, _, slice, vec)| {
                *method == name && !(if vec_module.is_some() { vec } else { slice }).is_empty()
            })
            .collect();
        let fits = |needs: Needs| match needs {
            Needs::Nothing => true,
            Needs::Numbers => elem.is_numeric(),
            Needs::Text => elem == Type::Str,
        };
        let Some((_, needs, slice, vec)) = named.iter().find(|(_, needs, ..)| fits(*needs)) else {
            return Err(self.no_list_method(name, &list.ty, &elem, !named.is_empty(), span));
        };
        let function = if vec_module.is_some() { vec } else { slice };
        let module = match (name, vec_module) {
            ("contains" | "index_of", Some(module)) => module,
            ("join", _) => self.library(Library::Text, name, span)?,
            _ if EACH.contains(&name) => self.library(Library::Each, name, span)?,
            _ => self.library(Library::Lists, name, span)?,
        };
        let sigs = self.sigs;
        if *needs == Needs::Text {
            let sig = &sigs[module][*function];
            let args = self.check_args(name, sig, Some(list), args, span)?;
            return Ok(call(sig, args, span));
        }
        let declared = &self.generics.functions[&(module, function.to_string())];
        let mut known = Bindings::new(self.generics, &declared.type_params);
        known.found.insert(declared.type_params[0].clone(), to_source(&elem));
        self.learn_rest(&mut known, declared, args, span)?;
        let method = Method { module, name: function, args: declared.type_params.iter().map(|p| known.found[p].clone()).collect() };
        if name == "sort_by_key" && !matches!(method.args[1], Type::Int | Type::U8 | Type::Float) {
            return Err(self
                .err("E0317", span, format!("'sort_by_key' needs a number for each element, found '{}'", method.args[1]))
                .with_hint("compare two elements with `sort_by`"));
        }
        if let Some(sig) = self.generics.methods.get(&method).and_then(|name| sigs[module].get(name)) {
            let args = self.check_args(name, sig, Some(list), args, span)?;
            return Ok(call(sig, args, span));
        }
        // The next round has the function for this type.
        let returned = if name == "min" || name == "max" { Some(elem) } else { known.apply(module, &declared.return_type) };
        self.generics.wanted.borrow_mut().push(method);
        let Some(ty) = returned else {
            return Err(self.err(PENDING, span, "the method is not expanded yet"));
        };
        let slot = self.alloc_anon_slot("__method", ty.clone());
        Ok(TExpr { kind: TExprKind::LoadLocal(slot), ty, span })
    }

    /// The types that only the arguments show, like the result of `map`.
    fn learn_rest(
        &mut self,
        known: &mut Bindings,
        declared: &FunctionDecl,
        args: &[Expr],
        span: Span,
    ) -> Result<(), CompileError> {
        let params = &declared.params[1..];
        if known.missing().is_none() {
            return Ok(());
        }
        self.check_arg_count(&format!("'{}'", declared.name), args.len(), params.len(), 0, false, span)?;
        // The last argument is the function, and says most.
        for (arg, param) in args.iter().zip(params).rev() {
            if known.needs(&param.ty) {
                let value = self.check_expr(arg)?;
                known.learn(&param.ty, &value.ty);
                if known.needs(&param.ty) {
                    return Err(self.err("E0301", arg.span, format!("'{}' expects a function here, found '{}'", declared.name, value.ty)));
                }
            }
        }
        Ok(())
    }

    fn no_list_method(&self, name: &str, list: &Type, elem: &Type, is_known: bool, span: Span) -> CompileError {
        if !is_known {
            let mut names: Vec<_> = METHODS.iter().map(|method| method.0).collect();
            names.dedup();
            return self
                .err("E0317", span, format!("type '{list}' has no method '{name}'"))
                .with_hint(format!("its methods from the standard library: {}", names.join(", ")));
        }
        let error = self.err("E0317", span, format!("'{name}' does not work with elements of the type '{elem}'"));
        match name {
            "sort" => error.with_hint(format!(
                "say what comes first: `sort_by(fn(a: {elem}, b: {elem}) -> int => ...)`, negative if `a` does"
            )),
            "join" => error.with_hint("it joins a 'str[]' or a 'Vec<str>'"),
            _ => error.with_hint("it works with numbers"),
        }
    }
}

fn vec_module(ty: &Type) -> Option<usize> {
    let Type::Pointer(object) = ty else { return None };
    let Type::Struct(Some(module), _) = object.as_ref() else { return None };
    module_id(module)
}
