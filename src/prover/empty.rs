//! Which values can be empty. A function value is never zero, and neither is
//! the tag of an interface or of an enum with payloads that numbers its
//! variants from 1. Memory that nobody has filled holds zeros all the same:
//! `make T[n]`, a place that `move` emptied, memory from C code. A program
//! without such memory for a type needs no checks for it, and every check here
//! goes away.
use std::collections::HashMap as Table;

use crate::diagnostics::Span;
use crate::sema::border::Border;
use crate::sema::checker::show::SHOW;
use crate::sema::ir::{StructLayout, TExpr, TExprKind, TFuncRef, TFunction, TStmt};
use crate::sema::names::is_written;
use crate::syntax::ast::{BinOp, Type};

use super::checks::{Check, Checks};
use super::effects::World;
use super::hash::{HashMap, HashSet};
use super::puns::conversions;
use super::walk::{each_expr, each_expr_mut, each_stmt, each_stmt_mut, own_exprs, own_exprs_mut};

/// Where an empty value comes from.
#[derive(Debug, Clone)]
pub(super) struct Source {
    pub text: String,
    /// The file, its text and the place, unless C code is the source.
    pub at: Option<(String, String, Span)>,
    /// C holds the object for the program and could clear it, but nothing in the
    /// program says so. The check stays, and strict mode counts it like an
    /// `assert`: a program has no way to prove what C does.
    pub is_lent: bool,
}

#[derive(Debug, Default)]
pub(super) struct Empty(HashMap<Type, Source>);

impl Empty {
    pub(super) fn source(&self, ty: &Type) -> Option<&Source> {
        self.0.get(ty)
    }

    pub(super) fn can_be(&self, ty: &Type) -> bool {
        self.0.contains_key(ty)
    }

    pub(super) fn find(world: &World, functions: &[TFunction], tests: &[TFunction]) -> Self {
        let mut found = Finder { layouts: world.layouts, found: HashMap::default() };
        for func in functions.iter().chain(tests).filter(|func| !func.is_library) {
            found.function(func);
        }
        found.foreign(world, functions, tests);
        Self(found.found)
    }

    /// Puts the checks that are left into the calls of function values, and
    /// takes the text for empty values out of functions that print values which
    /// are never empty.
    pub(super) fn apply(&self, func: &mut TFunction, checks: &Checks, made: &mut Guards) {
        if func.key.contains(SHOW) {
            each_stmt_mut(&mut func.body, &mut |stmt| self.drop_text(stmt));
        }
        if self.0.is_empty() {
            return;
        }
        let (file, is_written) = (func.file.clone(), is_written(&func.name));
        let mut guard = |e: &mut TExpr| {
            let (span, is_place) = (e.span, e.taken_place().is_some());
            let TExprKind::CallIndirect { callee, .. } = &mut e.kind else { return };
            if !is_place && self.can_be(&callee.ty) && checks.needed(span, Check::Filled) {
                let is_made = is_written || span == Span::dummy();
                made.guard(callee, if is_made { String::new() } else { format!(" at {file}:{}", span.line) });
            }
        };
        each_stmt_mut(&mut func.body, &mut |stmt| {
            own_exprs_mut(stmt, &mut |e| each_expr_mut(e, &mut guard));
            // Contracts that run were never verified as code.
            if let TStmt::While { invariants: contracts, .. }
            | TStmt::For { invariants: contracts, .. }
            | TStmt::Return { runtime_ensures: contracts, .. } = stmt
            {
                contracts.iter_mut().for_each(|c| each_expr_mut(&mut c.expr, &mut guard));
            }
        });
    }

    /// `if tag == last { ... } else { return "Shape(?)"; }` without the `else`.
    fn drop_text(&self, stmt: &mut TStmt) {
        let TStmt::If { cond, then_body, else_body: Some(other), .. } = stmt else { return };
        let [TStmt::Return { value: Some(TExpr { kind: TExprKind::StrLit(text), .. }), .. }] = &other[..] else { return };
        let TExprKind::Binary { op: BinOp::Eq, lhs, .. } = &cond.kind else { return };
        let TExprKind::FieldLoad { base, offset: 0, .. } = &lhs.kind else { return };
        if text.ends_with("(?)") && !self.can_be(&base.ty) {
            *stmt = TStmt::Block(std::mem::take(then_body));
        }
    }
}

/// The functions that hand a function value on if it is not empty.
#[derive(Default)]
pub(super) struct Guards {
    known: Table<(Type, String), String>,
    made: Vec<TFunction>,
}

impl Guards {
    pub(super) fn add_to(self, registry: &mut Table<String, TFuncRef>, functions: &mut Vec<TFunction>) {
        for func in self.made {
            let callee = TFuncRef {
                is_extern: false,
                target_sym: func.sym_name.clone(),
                display_name: func.name.clone(),
                param_types: func.slot_types.clone(),
                param_names: func.slot_names.clone(),
                param_owned: func.param_owned.clone(),
                return_type: func.return_type.clone(),
                ret_is_i32: false,
                variadic: false,
                requires: Vec::new(),
                ensures: Vec::new(),
                result_slot: None,
            };
            registry.insert(func.key.clone(), callee);
            functions.push(func);
        }
    }

    fn guard(&mut self, callee: &mut TExpr, place: String) {
        let (ty, span) = (callee.ty.clone(), callee.span);
        let count = self.known.len();
        let symbol = self.known.entry((ty.clone(), place.clone())).or_insert_with(|| {
            let symbol = format!("__qed_filled_{count}");
            self.made.push(pass_on(&symbol, &ty, place, span));
            symbol
        });
        let kind = TExprKind::Call {
            target_sym: symbol.clone(),
            callee_key: symbol.clone(),
            args: vec![std::mem::replace(callee, TExpr { kind: TExprKind::NullLit, ty: Type::Ptr, span })],
            ret_is_i32: false,
            by_index: false,
            runtime_requires: Vec::new(),
        };
        *callee = TExpr { kind, ty, span };
    }
}

fn pass_on(symbol: &str, ty: &Type, place: String, span: Span) -> TFunction {
    let value = || TExpr { kind: TExprKind::LoadLocal(0), ty: ty.clone(), span };
    let null = TExpr { kind: TExprKind::NullLit, ty: Type::Ptr, span };
    let kind = TExprKind::Binary { op: BinOp::Neq, lhs: Box::new(value()), rhs: Box::new(null), check_div_zero: false };
    let check = TStmt::Prove {
        cond: TExpr { kind, ty: Type::Bool, span },
        raw_text: String::new(),
        message: None,
        runtime_failure: Some(format!("this function value is empty{place}: nothing was stored there yet")),
        relies_on: Vec::new(),
        span,
        emit_runtime_check: true,
    };
    TFunction {
        key: symbol.to_string(),
        name: symbol.to_string(),
        sym_name: symbol.to_string(),
        file: String::new(),
        is_library: false,
        source: String::new(),
        span,
        strict: false,
        is_entry_main: false,
        main_has_args: false,
        zero_stack: false,
        is_test: false,
        test_title: None,
        params: vec![("value".to_string(), 0, ty.clone())],
        param_owned: vec![false],
        slot_names: vec!["value".to_string()],
        slot_types: vec![ty.clone()],
        result_slot: None,
        return_type: ty.clone(),
        requires: Vec::new(),
        ensures: Vec::new(),
        body: vec![check, TStmt::Return { value: Some(value()), span, runtime_ensures: Vec::new() }],
    }
}

struct Finder<'a> {
    layouts: &'a Table<String, StructLayout>,
    found: HashMap<Type, Source>,
}

impl Finder<'_> {
    /// The library fills its memory before it hands any of it out, so only the
    /// code of the program counts.
    fn function(&mut self, func: &TFunction) {
        let source = |text: String, span: Span| Source { text, at: Some((func.file.clone(), func.source.clone(), span)), is_lent: false };
        let mut checked: HashSet<*const TExpr> = HashSet::default();
        each_stmt(&func.body, &mut |stmt: &TStmt| {
            own_exprs(stmt, &mut |e| each_expr(e, &mut |e: &TExpr| match &e.kind {
                TExprKind::MakeSlice { elem_ty, .. } => {
                    self.held(elem_ty, true, &source(format!("`make {elem_ty}[...]` fills its elements with zeros"), e.span));
                }
                TExprKind::NewArray { elem_ty, .. } => {
                    self.held(elem_ty, true, &source(format!("`new {elem_ty}[...]` fills its elements with zeros"), e.span));
                }
                // `v[i].x` reads the element itself, after a check of `i`.
                TExprKind::IndexLoad { base, index, .. } if is_checked(index) => {
                    checked.insert(std::ptr::from_ref::<TExpr>(base));
                }
                // `v.data[i]` may read memory that nobody has filled.
                TExprKind::FieldLoad { base, field_ty: Type::Pointer(elem), .. }
                    if self.is_container(&base.ty)
                        && !checked.contains(&std::ptr::from_ref(e))
                        && !matches!(base.kind, TExprKind::LoadLocal(slot) if func.slot_names[slot] == "__qed_for_iter") =>
                {
                    self.held(elem, true, &source("the memory of a container has room for elements that nobody has stored".into(), e.span));
                }
                _ => {
                    if let Some(place) = e.taken_place() {
                        self.held(&place.ty, true, &source("`move` leaves zeros behind".into(), e.span));
                    }
                }
            }));
        });
    }

    /// `Vec` and `Map`: their memory has room for more than they hold.
    fn is_container(&self, ty: &Type) -> bool {
        key_of(ty.pointee()).and_then(|key| self.layouts.get(&key)).is_some_and(|layout| layout.sealed.is_some())
    }

    /// The tags of the variants, for an enum with payloads.
    fn is_never_zero(&self, ty: &Type) -> bool {
        match ty {
            Type::Fn { .. } => true,
            Type::Enum(key, _) => self
                .layouts
                .get(key)
                .is_some_and(|layout| layout.is_data_enum && layout.enum_variants.iter().all(|(tag, _)| *tag != 0)),
            _ => false,
        }
    }

    /// Memory from C and memory that is used with two types.
    fn foreign(&mut self, world: &World, functions: &[TFunction], tests: &[TFunction]) {
        // The library brings its pointers back to their own type.
        let own = || functions.iter().chain(tests).filter(|func| !func.is_library);
        let mut changes: HashSet<(Type, Type)> = HashSet::default();
        conversions(own(), world.registry, &mut |from, to, _| {
            if from != to {
                changes.insert((from.clone(), to.clone()));
            }
        });
        let is_bare = |ty: &Type| matches!(ty, Type::Ptr | Type::Str);
        let text = "a pointer to memory of another type is used as one to this type".to_string();
        let source = Source { text, at: None, is_lent: false };
        for (from, to) in &changes {
            match (from, to) {
                (Type::Pointer(a), Type::Pointer(b)) => [a, b].iter().for_each(|ty| self.held(ty, false, &source)),
                // The program has given its own object away as a `ptr` before.
                (_, Type::Pointer(inner)) if is_bare(from) && !changes.contains(&(to.clone(), Type::Ptr)) => {
                    self.held(inner, false, &source);
                }
                _ => {}
            }
        }
        let typed = Border::new(world.registry, world.layouts, std::iter::empty(), None);
        self.written(&typed, "the C functions of the program can leave zeros in memory of this type", false);
        self.written(&world.border, "C code gets an object that leads to such a value", true);
    }

    fn written(&mut self, border: &Border, text: &str, is_lent: bool) {
        for ty in border.written().filter(|ty| self.is_never_zero(ty)).cloned().collect::<Vec<_>>() {
            self.found.entry(ty).or_insert_with(|| Source { text: text.to_string(), at: None, is_lent });
        }
    }

    /// Everything that lies in a value of this type, up to the pointers in it.
    /// With `is_zero` an enum has the variant 0, and not every other one too.
    fn held(&mut self, ty: &Type, is_zero: bool, source: &Source) {
        let mut seen: HashSet<Type> = HashSet::default();
        let mut work = vec![ty.clone()];
        while let Some(ty) = work.pop() {
            if !seen.insert(ty.clone()) {
                continue;
            }
            if self.is_never_zero(&ty) {
                self.found.entry(ty.clone()).or_insert_with(|| source.clone());
            }
            let Some(layout) = key_of(&ty).and_then(|key| self.layouts.get(&key)) else { continue };
            work.extend(layout.enum_variants.iter().filter(|(tag, _)| !is_zero || *tag == 0).filter_map(|(_, payload)| payload.clone()));
            if !layout.is_data_enum {
                work.extend(layout.fields.iter().map(|(_, ty, _)| ty.clone()));
            }
        }
    }
}

fn key_of(ty: &Type) -> Option<String> {
    match ty {
        Type::Enum(key, _) => Some(key.clone()),
        Type::Struct(Some(module), name) => Some(format!("{module}::{name}")),
        _ => None,
    }
}

/// The index went through the check of a container. The program may have
/// functions with these names too, but only the compiler sets `by_index`.
fn is_checked(index: &TExpr) -> bool {
    matches!(&index.kind, TExprKind::Call { callee_key, by_index: true, .. }
        if callee_key.ends_with("__check_index") || callee_key.ends_with("__position"))
}
