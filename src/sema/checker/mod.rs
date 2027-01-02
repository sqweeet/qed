mod coverage;
mod dynamic;
mod keep;
mod expr;
mod args;
mod array;
pub(crate) mod clone;
mod closure;
pub(crate) mod equal;
mod foreign;
mod generic;
mod index;
pub(crate) mod key;
mod list;
mod lift;
pub(crate) mod literal;
mod make;
mod map;
mod matching;
mod moves;
mod narrow;
mod panic;
mod pattern;
mod place;
mod print;
pub(crate) mod range;
mod sealed;
pub(crate) mod show;
mod stmt;
mod text;
mod typecall;
mod value;
mod variable;

use std::collections::{HashMap, HashSet};

use crate::diagnostics::{CompileError, Span};
use crate::syntax::ast::*;
use crate::syntax::captures::Captures;
use crate::syntax::loader::LoadedModule;

use super::infer::Generics;
use super::ir::*;
use super::FuncSig;

/// The declarations of the whole program.
pub(crate) struct Tables<'a> {
    pub sigs: &'a [HashMap<String, FuncSig>],
    pub struct_exists: &'a HashMap<(usize, String), Span>,
    pub struct_layouts: &'a HashMap<String, StructLayout>,
    pub enums: &'a HashMap<(usize, String), EnumDef>,
    pub consts: &'a HashMap<(usize, String), ConstVal>,
    pub generics: &'a Generics,
}

pub struct FnChecker<'a> {
    pub(super) module: &'a LoadedModule,
    pub(super) sigs: &'a [HashMap<String, FuncSig>],
    pub(super) struct_exists: &'a HashMap<(usize, String), Span>,
    pub(super) struct_layouts: &'a HashMap<String, StructLayout>,
    pub(super) enums: &'a HashMap<(usize, String), EnumDef>,
    pub(super) consts: &'a HashMap<(usize, String), ConstVal>,
    pub(super) generics: &'a Generics,
    /// The name of the function, to find a call in it again.
    pub(super) function: String,
    pub(super) scopes: Vec<HashMap<String, (usize, Type)>>,
    pub slot_names: Vec<String>,
    pub slot_types: Vec<Type>,
    pub(super) return_type: Type,
    pub(super) loop_depth: usize,
    /// Checking a condition of a contract, which may only read values.
    pub in_contract: bool,
    pub(super) defer_depth: usize,
    pub(super) targets: Vec<value::Target>,
    /// Statements that an expression waits for, by the slot of its value.
    pub(super) setups: HashMap<usize, Vec<TStmt>>,
    /// The variable that gets the value of this expression.
    pub(super) naming: Option<String>,
    /// What the function values in this function use.
    pub captures: Captures,
    /// The functions of variables that always hold the same closure.
    pub(super) fixed: HashMap<usize, String>,
    /// Variables that the branches of a value fill directly.
    pub(super) filled: HashSet<usize>,
}

impl<'a> FnChecker<'a> {
    pub(crate) fn new(module: &'a LoadedModule, tables: &Tables<'a>, function: &str, return_type: Type) -> Self {
        Self {
            module,
            sigs: tables.sigs,
            struct_exists: tables.struct_exists,
            struct_layouts: tables.struct_layouts,
            enums: tables.enums,
            consts: tables.consts,
            generics: tables.generics,
            function: function.to_string(),
            scopes: vec![HashMap::new()],
            slot_names: Vec::new(),
            slot_types: Vec::new(),
            return_type,
            loop_depth: 0,
            in_contract: false,
            defer_depth: 0,
            targets: Vec::new(),
            setups: HashMap::new(),
            naming: None,
            captures: Captures::new(),
            fixed: HashMap::new(),
            filled: HashSet::new(),
        }
    }

    pub(super) fn err(&self, code: &'static str, span: Span, msg: impl Into<String>) -> CompileError {
        CompileError::with_span(code, &self.module.display_name, &self.module.source, span, msg)
    }

    pub(super) fn push_scope(&mut self) {
        self.scopes.push(HashMap::new());
    }

    pub(super) fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    pub fn alloc_anon_slot(&mut self, name: &str, ty: Type) -> usize {
        let slot = self.slot_types.len();
        self.slot_names.push(name.to_string());
        self.slot_types.push(ty);
        slot
    }

    pub fn declare_var(&mut self, name: &str, ty: Type, span: Span) -> Result<usize, CompileError> {
        if ty == Type::Void || ty == Type::Null {
            return Err(self
                .err("E0301", span, format!("cannot infer concrete type for '{}'", name))
                .with_hint("add an explicit type annotation, e.g. `let p: *float = null;`"));
        }
        // `_` takes a value that nobody reads, any number of times.
        if name == "_" {
            return Ok(self.alloc_anon_slot(name, ty));
        }
        let scope = self.scopes.last_mut().unwrap();
        if scope.contains_key(name) {
            return Err(self.err(
                "E0308",
                span,
                format!("variable '{}' already declared in this scope", name),
            ));
        }
        let slot = self.slot_types.len();
        self.slot_names.push(name.to_string());
        self.slot_types.push(ty.clone());
        scope.insert(name.to_string(), (slot, ty));
        Ok(slot)
    }

    pub(super) fn lookup_var(&self, name: &str) -> Option<(usize, Type)> {
        for scope in self.scopes.iter().rev() {
            if let Some((slot, ty)) = scope.get(name) {
                return Some((*slot, ty.clone()));
            }
        }
        None
    }

    pub(super) fn types_compatible(&self, expected: &Type, actual: &Type) -> bool {
        expected == actual
            || (*actual == Type::Null && (expected.is_pointer_like() || *expected == Type::Str))
            || (*expected == Type::Ptr && actual.is_pointer_like())
    }

    pub(super) fn mismatch_hint(&self, expected: &Type, actual: &Type) -> Option<String> {
        match (expected, actual) {
            (expected, actual) if expected.is_numeric() && actual.is_numeric() => {
                Some(format!("convert explicitly with `as {expected}`"))
            }
            (Type::Pointer(_), Type::Ptr) => {
                Some(format!("cast raw pointer explicitly with `as {}`", expected))
            }
            (Type::Slice(_), array) if self.array_layout(array).is_some() => {
                Some("`data[..]` copies an inline array into a slice".to_string())
            }
            _ => self.interface_hint(expected, actual).or_else(|| closure::closure_hint(expected, actual)),
        }
    }

    pub(super) fn find_enum_def_by_key(&self, key: &str) -> Option<&EnumDef> {
        self.enums.values().find(|e| e.canonical_key == key)
    }

    pub(super) fn find_data_enum_by_display(&self, name: &str) -> Option<&EnumDef> {
        self.enums
            .values()
            .find(|e| e.is_data && e.display_name == name)
    }

    /// `Vec` and `Map` live on the heap: their elements belong to one object.
    pub(super) fn ensure_by_value(&self, ty: &Type, span: Span) -> Result<(), CompileError> {
        let Type::Struct(Some(module), name) = ty else { return Ok(()) };
        let layout = self.struct_layouts.get(&format!("{module}::{name}"));
        if layout.is_none_or(|l| l.live_elems.is_none() && l.map_drop.is_none() && l.release.is_none()) {
            return Ok(());
        }
        Err(self
            .err("E0301", span, format!("'{ty}' is a container and cannot be stored by value"))
            .with_hint(format!("use a pointer to it: `*{ty}`")))
    }

    pub(super) fn const_val_to_expr(&self, cv: &ConstVal, span: Span) -> TExpr {
        match cv {
            ConstVal::Int(n) => TExpr { kind: TExprKind::IntLit(*n), ty: Type::Int, span },
            ConstVal::U8(b) => TExpr { kind: TExprKind::IntLit(*b as i64), ty: Type::U8, span },
            ConstVal::Narrow(_, n) => TExpr { kind: TExprKind::IntLit(*n), ty: cv.ty(), span },
            ConstVal::F32(f) => TExpr { kind: TExprKind::FloatLit(*f), ty: Type::F32, span },
            ConstVal::Float(f) => TExpr { kind: TExprKind::FloatLit(*f), ty: Type::Float, span },
            ConstVal::Bool(b) => TExpr { kind: TExprKind::BoolLit(*b), ty: Type::Bool, span },
            ConstVal::Str(s) => TExpr { kind: TExprKind::StrLit(s.clone()), ty: Type::Str, span },
            ConstVal::Enum(ty, tag) => TExpr { kind: TExprKind::IntLit(*tag), ty: ty.clone(), span },
            ConstVal::Array { sym, .. } => {
                let target_sym = sym.clone().expect("collected constants have a place");
                TExpr { kind: TExprKind::FuncRef { target_sym }, ty: cv.ty(), span }
            }
            ConstVal::Var { sym, object, ty, offset } => {
                let kind = TExprKind::FuncRef { target_sym: sym.clone() };
                let base = TExpr { kind, ty: Type::Pointer(Box::new(object.clone())), span };
                let kind = TExprKind::FieldLoad { base: Box::new(base), offset: *offset, field_ty: ty.clone() };
                TExpr { kind, ty: ty.clone(), span }
            }
        }
    }

    pub(super) fn build_assign_value(
        &self,
        lhs_load: TExpr,
        lhs_ty: &Type,
        op: AssignOp,
        mut rhs: TExpr,
        span: Span,
    ) -> Result<TExpr, CompileError> {
        match op {
            AssignOp::Assign => {
                if !self.types_compatible(lhs_ty, &rhs.ty) {
                    let mut err = self.err(
                        "E0301",
                        rhs.span,
                        format!("cannot assign '{}' to target of type '{}'", rhs.ty, lhs_ty),
                    );
                    let variable = matches!(lhs_load.kind, TExprKind::LoadLocal(_));
                    let hint = if variable { closure::variable_hint(lhs_ty, &rhs.ty) } else { None };
                    if let Some(h) = hint.or_else(|| self.mismatch_hint(lhs_ty, &rhs.ty)) {
                        err = err.with_hint(h);
                    }
                    return Err(err);
                }
                if rhs.ty == Type::Null {
                    rhs.ty = lhs_ty.clone();
                }
                Ok(rhs)
            }
            AssignOp::AddAssign if *lhs_ty == Type::Str && rhs.ty == Type::Str => Ok(TExpr {
                kind: TExprKind::StrBuild { parts: vec![lhs_load, rhs], specs: Vec::new(), arena_slot: None },
                ty: Type::Str,
                span,
            }),
            AssignOp::AddAssign | AssignOp::SubAssign | AssignOp::MulAssign | AssignOp::DivAssign => {
                if !lhs_ty.is_numeric() || lhs_ty != &rhs.ty {
                    let mut err = self.err(
                        "E0301",
                        span,
                        format!(
                            "compound assignment requires matching numeric operands, found '{}' and '{}'",
                            lhs_ty, rhs.ty
                        ),
                    );
                    if let Some(h) = self.mismatch_hint(lhs_ty, &rhs.ty) {
                        err = err.with_hint(h);
                    }
                    return Err(err);
                }
                let bin_op = match op {
                    AssignOp::AddAssign => BinOp::Add,
                    AssignOp::SubAssign => BinOp::Sub,
                    AssignOp::MulAssign => BinOp::Mul,
                    AssignOp::DivAssign => BinOp::Div,
                    _ => unreachable!(),
                };
                Ok(narrow::arith(bin_op, lhs_load, rhs, span))
            }
            AssignOp::ModAssign
            | AssignOp::BitAndAssign
            | AssignOp::BitOrAssign
            | AssignOp::BitXorAssign
            | AssignOp::ShlAssign
            | AssignOp::ShrAssign => {
                if !lhs_ty.is_integer() || lhs_ty != &rhs.ty {
                    return Err(self.err(
                        "E0301",
                        span,
                        format!(
                            "this compound assignment requires matching integer operands, found '{}' and '{}'",
                            lhs_ty, rhs.ty
                        ),
                    ));
                }
                let bin_op = match op {
                    AssignOp::ModAssign => BinOp::Mod,
                    AssignOp::BitAndAssign => BinOp::BitAnd,
                    AssignOp::BitOrAssign => BinOp::BitOr,
                    AssignOp::BitXorAssign => BinOp::BitXor,
                    AssignOp::ShlAssign => BinOp::Shl,
                    AssignOp::ShrAssign => BinOp::Shr,
                    _ => unreachable!(),
                };
                Ok(narrow::arith(bin_op, lhs_load, rhs, span))
            }
        }
    }

    /// Fields marked `own` and slice fields belong to their object.
    pub(super) fn is_owned_field(&self, base: &Type, offset: usize) -> bool {
        self.object_layout(base).is_some_and(|layout| layout.owned_fields.iter().any(|(at, _)| *at == offset))
    }

    /// Fields marked `own` whose type owns nothing, see `StructLayout`.
    pub(super) fn is_plain_field(&self, base: &Type, offset: usize) -> bool {
        self.object_layout(base).is_some_and(|layout| layout.plain_fields.contains(&offset))
    }

    fn object_layout(&self, base: &Type) -> Option<&StructLayout> {
        let object = if let Type::Pointer(object) = base { object } else { base };
        let Type::Struct(Some(module), name) = object else { return None };
        self.struct_layouts.get(&format!("{module}::{name}"))
    }

    pub(super) fn lookup_struct_field(
        &self,
        base_ty: &Type,
        field: &str,
        span: Span,
    ) -> Result<(usize, Type), CompileError> {
        let (field, parts) = field.split_once('/').map_or((field, None), |(field, parts)| (field, parts.parse().ok()));
        let tuple = self.tuple_parts(base_ty.pointee());
        if let (Some(parts), Some(members)) = (parts, &tuple) {
            if members.len() != parts {
                return Err(self.wrong_count(parts, members.len(), &base_ty.to_string(), span));
            }
        } else if parts.is_some() {
            return Err(self
                .err("E0313", span, format!("the pattern of a tuple cannot match '{base_ty}'"))
                .with_hint("write one name for the whole value"));
        }
        let key = match base_ty {
            Type::Pointer(inner) => match inner.as_ref() {
                Type::Struct(Some(m), sname) => format!("{}::{}", m, sname),
                _ => {
                    return Err(self.err(
                        "E0313",
                        span,
                        format!(
                            "cannot access field '{}' on non-struct pointer '{}'",
                            field, base_ty
                        ),
                    ));
                }
            },
            Type::Struct(Some(m), sname) => format!("{}::{}", m, sname),
            other => {
                return Err(self.err(
                    "E0313",
                    span,
                    format!("cannot access field '{}' on value of type '{}'", field, other),
                ));
            }
        };
        let Some(layout) = self.struct_layouts.get(&key) else {
            return Err(self.err("E0313", span, "unknown struct layout"));
        };
        if self.array_layout(base_ty.pointee()).is_some() {
            return Err(self
                .err("E0313", span, format!("'{field}' of the inline array '{base_ty}' cannot be changed"))
                .with_hint("change an element, `data[i] = x`, or the whole array, `data = [...]`"));
        }
        for (fname, fty, offset) in &layout.fields {
            if fname == field {
                return Ok((*offset, fty.clone()));
            }
        }
        if let Some(members) = tuple {
            let field = field.trim_start_matches('_');
            return Err(self
                .err("E0313", span, format!("the tuple '{}' has no member '{field}'", base_ty.pointee()))
                .with_hint(format!("its members are 0 to {}", members.len() - 1)));
        }
        let available: Vec<&str> = layout.fields.iter().map(|(n, _, _)| n.as_str()).collect();
        Err(self
            .err(
                "E0313",
                span,
                format!("struct '{}' has no field '{}'", layout.display_name, field),
            )
            .with_hint(format!("available fields: {}", available.join(", "))))
    }
}
