//! Expressions, with the arithmetic of the machine.
use crate::prover::checks::Check;
use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::{BinOp, Type, UnaryOp};

use super::memory::{Kind, Value};
use super::{Machine, Run, Stop};

impl<'a> Machine<'a> {
    pub(super) fn int(&mut self, expr: &'a TExpr) -> Run<i64> {
        match self.eval(expr)? {
            Value::Int(v) => Ok(v),
            _ => Err(Stop::Unknown),
        }
    }

    pub(super) fn test(&mut self, expr: &'a TExpr) -> Run<bool> {
        match self.eval(expr)? {
            Value::Bool(v) => Ok(v),
            _ => Err(Stop::Unknown),
        }
    }

    pub(super) fn eval(&mut self, expr: &'a TExpr) -> Run<Value> {
        let value = self.compute(expr)?;
        // One operation on `f32` rounds the same way after 64-bit arithmetic.
        Ok(match value {
            Value::Float(v) if expr.ty == Type::F32 => Value::Float(v as f32 as f64),
            value => value,
        })
    }

    fn compute(&mut self, expr: &'a TExpr) -> Run<Value> {
        Ok(match &expr.kind {
            TExprKind::IntLit(v) => Value::Int(*v),
            TExprKind::FloatLit(v) => Value::Float(*v),
            TExprKind::BoolLit(v) => Value::Bool(*v),
            TExprKind::StrLit(text) => {
                let bytes = text.as_bytes();
                let len = bytes.iter().position(|&b| b == 0).unwrap_or(bytes.len());
                Value::Str(bytes[..len].into())
            }
            TExprKind::NullLit => Value::Null,
            TExprKind::LoadLocal(slot) | TExprKind::Move { slot } => {
                self.frame().slots.get(*slot).cloned().flatten().unwrap_or(Value::Unset)
            }
            TExprKind::Unary { op, expr: inner } => {
                let ty = &expr.ty;
                match (op, self.eval(inner)?) {
                    (UnaryOp::Not, Value::Bool(v)) => Value::Bool(!v),
                    (UnaryOp::Neg, Value::Float(v)) => Value::Float(-v),
                    (UnaryOp::Neg, Value::Int(v)) => Value::Int(ty.wrap_int(v.wrapping_neg())),
                    (UnaryOp::BitNot, Value::Int(v)) => Value::Int(ty.wrap_int(!v)),
                    _ => return Err(Stop::Unknown),
                }
            }
            TExprKind::Binary { op: op @ (BinOp::And | BinOp::Or), lhs, rhs, .. } => {
                let left = self.test(lhs)?;
                Value::Bool(if left == (*op == BinOp::And) { self.test(rhs)? } else { left })
            }
            TExprKind::Binary { op, lhs, rhs, .. } => {
                let (a, b) = (self.eval(lhs)?, self.eval(rhs)?);
                if let (true, Value::Int(y)) = (op.divides(), &b) {
                    self.require(*y != 0, expr.span, Check::Divisor)?;
                }
                binary(*op, a, b, &lhs.ty)?
            }
            TExprKind::Cast { expr: inner, from_ty, to_ty } => {
                let value = self.eval(inner)?;
                if let (Value::Int(v), Type::Int, Type::Enum(key, _)) = (&value, from_ty, to_ty) {
                    self.require(self.world.enums.contains(key, *v), expr.span, Check::Variant)?;
                }
                self.cast(value, from_ty, to_ty)?
            }
            TExprKind::Call { target_sym, callee_key, args, .. } => {
                let mut vals = Vec::with_capacity(args.len());
                for arg in args {
                    vals.push(self.eval(arg)?);
                }
                let requires = self.world.registry.get(callee_key).map_or(&[][..], |f| &f.requires);
                self.call(target_sym, vals, requires, expr.span)?
            }
            TExprKind::BuiltinPrint { args, .. } => {
                for arg in args {
                    self.eval(arg)?;
                }
                Value::Unset
            }
            TExprKind::BuiltinFree { ptr_expr, .. } => {
                self.eval(ptr_expr)?;
                Value::Unset
            }
            TExprKind::IndexLoad { base, index, elem_ty, is_slice, .. } => {
                let (base, index) = (self.eval(base)?, self.int(index)?);
                match base {
                    Value::Slice(obj, len) if *is_slice => {
                        self.require((0..len).contains(&index), expr.span, Check::Load)?;
                        let size = self.size(elem_ty);
                        self.load((obj, index as usize * size), elem_ty)
                    }
                    Value::Address(obj, start) => {
                        let place = self.memory.element((obj, start), index, self.size(elem_ty))?;
                        self.load(place, elem_ty)
                    }
                    // The byte behind the end is the terminator.
                    Value::Str(text) if (0..=text.len() as i64).contains(&index) => {
                        Value::Int(text.get(index as usize).copied().unwrap_or(0).into())
                    }
                    _ => return Err(Stop::Unknown),
                }
            }
            TExprKind::FieldLoad { base, offset, field_ty } => match self.eval(base)? {
                Value::Address(obj, start) => self.load((obj, start + offset), field_ty),
                _ => return Err(Stop::Unknown),
            },
            TExprKind::SliceLen { slice } => match self.eval(slice)? {
                Value::Slice(_, len) => Value::Int(len),
                _ => return Err(Stop::Unknown),
            },
            TExprKind::SlicePtr { slice } => match self.eval(slice)? {
                Value::Slice(obj, _) => Value::Address(obj, 0),
                _ => return Err(Stop::Unknown),
            },
            TExprKind::StrLen { expr } => match self.eval(expr)? {
                Value::Str(text) => Value::Int(text.len() as i64),
                _ => return Err(Stop::Unknown),
            },
            TExprKind::StrBuild { parts, specs, .. } if specs.is_empty() => {
                let mut text = Vec::new();
                for part in parts {
                    match self.eval(part)? {
                        Value::Str(part) => text.extend_from_slice(&part),
                        Value::Int(v) if part.ty == Type::Int => text.extend(v.to_string().bytes()),
                        _ => return Err(Stop::Unknown),
                    }
                }
                self.left = self.left.checked_sub(text.len() / 16).ok_or(Stop::Unknown)?;
                Value::Str(text.into())
            }
            TExprKind::MakeSlice { len, elem_ty, .. } | TExprKind::NewArray { len, elem_ty, .. } => {
                let len = self.int(len)?;
                self.require(len >= 0, expr.span, Check::Length)?;
                // More than this could stop the real program.
                if len > 1 << 20 {
                    return Err(Stop::Unknown);
                }
                let is_slice = matches!(expr.kind, TExprKind::MakeSlice { .. });
                let obj = self.memory.allocate(if is_slice { Kind::Zero } else { Kind::Unset });
                self.memory.set_size(obj, len as usize * self.size(elem_ty));
                if is_slice { Value::Slice(obj, len) } else { Value::Address(obj, 0) }
            }
            TExprKind::ArrayLit { elem_ty, elems, .. } => {
                let obj = self.memory.allocate(Kind::Unset);
                let size = self.size(elem_ty);
                for (i, elem) in elems.iter().enumerate() {
                    let value = self.eval(elem)?;
                    self.store((obj, i * size), elem_ty, value)?;
                }
                Value::Slice(obj, elems.len() as i64)
            }
            TExprKind::NewStruct { field_inits, .. } => {
                let obj = self.memory.allocate(Kind::Unset);
                for (offset, ty, init) in field_inits {
                    let value = self.eval(init)?;
                    self.store((obj, *offset), ty, value)?;
                }
                Value::Address(obj, 0)
            }
            TExprKind::EncodedInt(_)
            | TExprKind::EncryptedStr { .. }
            | TExprKind::StrBuild { .. }
            | TExprKind::FuncRef { .. }
            | TExprKind::CallIndirect { .. } => return Err(Stop::Unknown),
        })
    }

    fn cast(&self, value: Value, from: &Type, to: &Type) -> Run<Value> {
        let whole = |ty: &Type| ty.is_integer() || matches!(ty, Type::Enum(..));
        let pointer = |ty: &Type| matches!(ty, Type::Pointer(_));
        Ok(match value {
            _ if from == to => value,
            Value::Int(v) if whole(from) && whole(to) => Value::Int(to.wrap_int(v)),
            Value::Int(v) if whole(from) && *to == Type::Float => Value::Float(from.number(v) as f64),
            Value::Float(_) if from.is_float() && to.is_float() => value,
            Value::Bool(v) if whole(to) => Value::Int(v.into()),
            Value::Float(v) if *to == Type::Int && v.abs() < 9e18 => Value::Int(v as i64),
            Value::Float(v) if to.is_u64() && (0.0..1.8e19).contains(&v) => Value::Int(v as u64 as i64),
            Value::Null => value,
            Value::Address(..) if pointer(from) && *to == Type::Ptr => value,
            // The address of a struct that is stored by value.
            Value::Address(..) if !pointer(from) && matches!(to, Type::Pointer(inner) if &**inner == from) => value,
            _ => return Err(Stop::Unknown),
        })
    }
}

/// `ty` is the type of both operands.
fn binary(op: BinOp, a: Value, b: Value, ty: &Type) -> Run<Value> {
    use std::cmp::Ordering;
    let ordered = |order: Option<Ordering>| {
        Some(match op {
            BinOp::Eq => order == Some(Ordering::Equal),
            BinOp::Neq => order != Some(Ordering::Equal),
            BinOp::Lt => order == Some(Ordering::Less),
            BinOp::Lte => matches!(order, Some(Ordering::Less | Ordering::Equal)),
            BinOp::Gt => order == Some(Ordering::Greater),
            BinOp::Gte => matches!(order, Some(Ordering::Greater | Ordering::Equal)),
            _ => return None,
        })
    };
    let same = |equal: bool| match op {
        BinOp::Eq => Ok(Value::Bool(equal)),
        BinOp::Neq => Ok(Value::Bool(!equal)),
        _ => Err(Stop::Unknown),
    };
    match (a, b) {
        (Value::Int(a), Value::Int(b)) => {
            if let Some(result) = ordered(Some(ty.number(a).cmp(&ty.number(b)))) {
                return Ok(Value::Bool(result));
            }
            let (x, y) = (a as u64, b as u64);
            let value = match op {
                BinOp::Div if ty.is_u64() && y != 0 => (x / y) as i64,
                BinOp::Mod if ty.is_u64() && y != 0 => (x % y) as i64,
                BinOp::Shr if ty.is_u64() && y < 64 => (x >> y) as i64,
                BinOp::Add => a.wrapping_add(b),
                BinOp::Sub => a.wrapping_sub(b),
                BinOp::Mul => a.wrapping_mul(b),
                BinOp::Div => a.wrapping_div(b),
                BinOp::Mod => a.wrapping_rem(b),
                BinOp::BitAnd => a & b,
                BinOp::BitOr => a | b,
                BinOp::BitXor => a ^ b,
                BinOp::Shl if (0..64).contains(&b) => a << b,
                BinOp::Shr if (0..64).contains(&b) => a >> b,
                _ => return Err(Stop::Unknown),
            };
            Ok(Value::Int(ty.wrap_int(value)))
        }
        (Value::Float(a), Value::Float(b)) => {
            if let Some(result) = ordered(a.partial_cmp(&b)) {
                return Ok(Value::Bool(result));
            }
            Ok(Value::Float(match op {
                BinOp::Add => a + b,
                BinOp::Sub => a - b,
                BinOp::Mul => a * b,
                BinOp::Div => a / b,
                _ => return Err(Stop::Unknown),
            }))
        }
        (Value::Bool(a), Value::Bool(b)) => same(a == b),
        (Value::Null, Value::Null) => same(true),
        (Value::Null, Value::Address(..) | Value::Slice(..) | Value::Str(_))
        | (Value::Address(..) | Value::Slice(..) | Value::Str(_), Value::Null) => same(false),
        (Value::Address(a, x), Value::Address(b, y)) => same((a, x) == (b, y)),
        _ => Err(Stop::Unknown),
    }
}
