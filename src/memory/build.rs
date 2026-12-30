//! Short constructors for the IR this pass generates.

use crate::diagnostics::Span;
use crate::sema::ir::{TExpr, TExprKind, TFunction, TStmt};
use crate::syntax::ast::{BinOp, Type, UnaryOp};

/// Names and types of a function's local slots.
#[derive(Debug, Clone, Default)]
pub(super) struct Slots {
    pub names: Vec<String>,
    pub types: Vec<Type>,
}

impl Slots {
    pub fn add(&mut self, name: &str, ty: Type) -> usize {
        self.names.push(name.to_string());
        self.types.push(ty);
        self.types.len() - 1
    }

    pub fn truncate(&mut self, len: usize) {
        self.names.truncate(len);
        self.types.truncate(len);
    }

    pub fn load(&self, slot: usize, span: Span) -> TExpr {
        local(slot, self.types[slot].clone(), span)
    }
}

pub(super) fn local(slot: usize, ty: Type, span: Span) -> TExpr {
    TExpr { kind: TExprKind::LoadLocal(slot), ty, span }
}

pub(super) fn int(value: i64, span: Span) -> TExpr {
    TExpr { kind: TExprKind::IntLit(value), ty: Type::Int, span }
}

pub(super) fn null(ty: Type, span: Span) -> TExpr {
    TExpr { kind: TExprKind::NullLit, ty, span }
}

/// Slices are never null, so an emptied field gets a slice of length zero.
pub(super) fn empty_slice(elem: &Type, span: Span) -> TExpr {
    let kind = TExprKind::MakeSlice {
        elem_ty: elem.clone(),
        len: Box::new(int(0, span)),
        check_non_neg: false,
        arena_slot: None,
    };
    TExpr { kind, ty: Type::Slice(Box::new(elem.clone())), span }
}

pub(super) fn slice_len(slice: TExpr) -> TExpr {
    let span = slice.span;
    TExpr { kind: TExprKind::SliceLen { slice: Box::new(slice) }, ty: Type::Int, span }
}

/// `slice[index]` for an index that is known to be inside.
pub(super) fn slice_element(slice: TExpr, index: TExpr, elem: &Type) -> TExpr {
    let span = slice.span;
    let kind = TExprKind::IndexLoad {
        base: Box::new(slice),
        index: Box::new(index),
        elem_ty: elem.clone(),
        is_slice: true,
        check_bounds: false,
    };
    TExpr { kind, ty: elem.clone(), span }
}

/// An enum value with this tag, its payload is zero.
pub(super) fn variant(ty: &Type, bytes: usize, tag: i64, payload: Option<Type>, span: Span) -> TExpr {
    let Type::Enum(key, _) = ty else { unreachable!("called for an enum") };
    let zero = |ty: &Type| match ty {
        Type::Bool => TExpr { kind: TExprKind::BoolLit(false), ty: Type::Bool, span },
        Type::Float | Type::F32 => TExpr { kind: TExprKind::FloatLit(0.0), ty: ty.clone(), span },
        _ => TExpr { ty: ty.clone(), ..int(0, span) },
    };
    let payload = payload.map(|ty| (8, ty.clone(), zero(&ty)));
    let field_inits = std::iter::once((0, Type::Int, int(tag, span))).chain(payload).collect();
    let kind = TExprKind::NewStruct { struct_key: key.clone(), size_bytes: bytes, field_inits, arena_slot: None };
    TExpr { kind, ty: ty.clone(), span }
}

pub(super) fn field(base: TExpr, offset: usize, ty: Type) -> TExpr {
    let span = base.span;
    TExpr {
        kind: TExprKind::FieldLoad { base: Box::new(base), offset, field_ty: ty.clone() },
        ty,
        span,
    }
}

/// An unchecked load from a raw buffer.
pub(super) fn element(base: TExpr, index: TExpr, ty: Type) -> TExpr {
    let span = base.span;
    TExpr {
        kind: TExprKind::IndexLoad {
            base: Box::new(base),
            index: Box::new(index),
            elem_ty: ty.clone(),
            is_slice: false,
            check_bounds: false,
        },
        ty,
        span,
    }
}

pub(super) fn binary(op: BinOp, lhs: TExpr, rhs: TExpr, ty: Type) -> TExpr {
    let span = lhs.span;
    TExpr {
        kind: TExprKind::Binary {
            op,
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
            check_div_zero: false,
        },
        ty,
        span,
    }
}

pub(super) fn compare(op: BinOp, lhs: TExpr, rhs: TExpr) -> TExpr {
    binary(op, lhs, rhs, Type::Bool)
}

pub(super) fn not(expr: TExpr) -> TExpr {
    let span = expr.span;
    TExpr {
        kind: TExprKind::Unary { op: UnaryOp::Not, expr: Box::new(expr) },
        ty: Type::Bool,
        span,
    }
}

/// The address held by a local. Comparing two `str` values compares text.
pub(super) fn address(local: TExpr) -> TExpr {
    TExpr { ty: Type::Ptr, ..local }
}

pub(super) fn not_null(local: TExpr) -> TExpr {
    let span = local.span;
    compare(BinOp::Neq, address(local), null(Type::Ptr, span))
}

pub(super) fn is_null(local: TExpr) -> TExpr {
    let span = local.span;
    compare(BinOp::Eq, address(local), null(Type::Ptr, span))
}

pub(super) fn call(name: &str, args: Vec<TExpr>, ty: Type, span: Span) -> TExpr {
    TExpr {
        kind: TExprKind::Call {
            target_sym: name.to_string(),
            callee_key: name.to_string(),
            args,
            ret_is_i32: false,
            by_index: false,
            runtime_requires: Vec::new(),
        },
        ty,
        span,
    }
}

pub(super) fn store(slot: usize, value: TExpr) -> TStmt {
    let span = value.span;
    TStmt::StoreLocal { slot, value, span }
}

pub(super) fn store_field(base: TExpr, offset: usize, value: TExpr) -> TStmt {
    let span = base.span;
    TStmt::StoreField { base, offset, field_ty: value.ty.clone(), value, span }
}

pub(super) fn when(cond: TExpr, then_body: Vec<TStmt>, else_body: Option<Vec<TStmt>>) -> TStmt {
    let span = cond.span;
    TStmt::If { cond, then_body, else_body, span }
}

pub(super) fn repeat(cond: TExpr, body: Vec<TStmt>) -> TStmt {
    let span = cond.span;
    TStmt::While { cond, invariants: Vec::new(), body, span }
}

/// A helper function with the first `params` slots as its parameters.
pub(super) fn function(name: &str, params: usize, ret: Type, slots: Slots, body: Vec<TStmt>) -> TFunction {
    TFunction {
        key: name.to_string(),
        name: name.to_string(),
        sym_name: name.to_string(),
        file: String::new(),
        is_library: false,
        source: String::new(),
        span: Span::dummy(),
        strict: false,
        is_entry_main: false,
        main_has_args: false,
        zero_stack: false,
        is_test: false,
        test_title: None,
        params: (0..params)
            .map(|i| (slots.names[i].clone(), i, slots.types[i].clone()))
            .collect(),
        param_owned: vec![false; params],
        slot_names: slots.names,
        slot_types: slots.types,
        result_slot: None,
        return_type: ret,
        requires: Vec::new(),
        ensures: Vec::new(),
        body,
    }
}

pub(super) fn cast(value: TExpr, to: Type) -> TExpr {
    let span = value.span;
    TExpr {
        kind: TExprKind::Cast {
            from_ty: value.ty.clone(),
            to_ty: to.clone(),
            expr: Box::new(value),
        },
        ty: to,
        span,
    }
}
