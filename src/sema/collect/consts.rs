//! Constants and the variables of modules. A constant array and all variables
//! live in static memory, see `ir::Static`. Every module has up to two objects
//! for its variables: one for numbers and functions, and one for everything that
//! can hold memory. The memory pass follows the second one like a parameter of
//! each function that uses it, see `memory::globals`.
use std::cell::Cell;
use std::collections::{HashMap, VecDeque};
use std::rc::Rc;

use crate::diagnostics::{CompileError, Span};
use crate::sema::checker::literal::{
    bits_or_smallest, fit_f32, fit_whole, fold_u64, fold_whole, in_64_bits, is_written, range_hint, WRAPS,
};
use crate::sema::ir::{ConstVal, EnumDef, Static, StaticValue, StructLayout};
use crate::sema::globals::start_order;
use crate::sema::types::{canonical_struct_key, resolve_type, validate_value_type};
use crate::syntax::ast::{BinOp, ConstDecl, Expr, ExprKind, Type, UnaryOp};
use crate::syntax::loader::{LoadedModule, Program};

/// The struct whose fields are the variables of a module. No program can write
/// this name.
const VARIABLES: &str = "module variables";
/// The same for the variables that can hold memory.
const MEMORY: &str = "module memory";

/// Is this the struct with the variables that can hold memory, or a pointer to it?
pub(crate) fn is_memory(ty: &Type) -> bool {
    match ty {
        Type::Pointer(inner) => is_memory(inner),
        Type::Struct(_, name) => name == MEMORY,
        _ => false,
    }
}

pub(crate) struct Constants {
    pub values: HashMap<(usize, String), ConstVal>,
    pub statics: Vec<Static>,
    /// Layouts of the structs named `VARIABLES` and `MEMORY`.
    pub layouts: Vec<StructLayout>,
}

pub(crate) fn collect_consts(
    program: &Program,
    struct_exists: &HashMap<(usize, String), Span>,
    enums: &HashMap<(usize, String), EnumDef>,
    structs: &HashMap<String, StructLayout>,
) -> Result<Constants, CompileError> {
    let mut out = Constants { values: HashMap::new(), statics: Vec::new(), layouts: Vec::new() };
    for module in start_order(program).into_iter().map(|id| &program.modules[id]) {
        let mut numbers = Variables::new(module, VARIABLES, "variables");
        let mut memory = Variables::new(module, MEMORY, "memory");
        let mut waiting: VecDeque<&ConstDecl> = module.ast.consts.iter().collect();
        let mut postponed = 0;
        while let Some(decl) = waiting.pop_front() {
            let later = Cell::new(false);
            let eval = Eval { module, consts: &out.values, enums, waiting: &waiting, later: &later };
            if out.values.contains_key(&(module.id, decl.name.clone())) {
                return Err(eval.err("E0300", decl.span, format!("duplicate const '{}'", decl.name)));
            }
            if decl.at_start {
                let ty = eval.declared_type(decl, struct_exists)?;
                let is_number = ty.is_numeric() || matches!(ty, Type::Bool | Type::Fn { .. })
                    || matches!(ty, Type::Enum(..)) && !ty.is_data_enum_with(structs);
                let object = if is_number { &mut numbers } else { &mut memory };
                let words = ty.size_bytes_with(structs).div_ceil(8).max(1);
                let place = object.add(&decl.name, ty, vec![StaticValue::Word(0); words], structs);
                out.values.insert((module.id, decl.name.clone()), place);
                continue;
            }
            let mut value = match eval.expr(&decl.value) {
                // It uses a constant from further down.
                Err(_) if later.get() && postponed < waiting.len() => {
                    waiting.push_back(decl);
                    postponed += 1;
                    continue;
                }
                value => value?,
            };
            postponed = 0;
            if let Some(ty) = &decl.ty {
                let want = resolve_type(module, ty, decl.span, struct_exists, enums, false)?;
                value = eval.fit(value, &want, &decl.value)?;
                if value.ty() != want {
                    let text = format!("const '{}' expects '{want}', found '{}'", decl.name, value.ty());
                    return Err(eval.err("E0301", decl.value.span, text));
                }
            }
            if decl.is_var {
                let first = eval.first_value(decl, &value)?;
                value = numbers.add(&decl.name, value.ty(), vec![first], structs);
            } else if let ConstVal::Array { elem, items, sym: None } = value {
                let sym = format!("_{}_const_{}", module.sym_prefix, decl.name);
                value = lay_out(&sym, &elem, &items, &mut out.statics);
            }
            out.values.insert((module.id, decl.name.clone()), value);
        }
        for object in [numbers, memory].into_iter().filter(|object| !object.layout.fields.is_empty()) {
            out.statics.push(object.data);
            out.layouts.push(object.layout);
        }
    }
    Ok(out)
}

/// The static object with variables of a module.
struct Variables {
    data: Static,
    layout: StructLayout,
    ty: Type,
}

impl Variables {
    fn new(module: &LoadedModule, name: &str, suffix: &str) -> Self {
        let layout = StructLayout {
            canonical_key: canonical_struct_key(module.id, name),
            display_name: name.to_string(),
            size_bytes: 0,
            c_align: None,
            fields: Vec::new(),
            owned_fields: Vec::new(),
            plain_fields: Vec::new(),
            buffers: Vec::new(),
            live_elems: None,
            is_copyable: true,
            is_data_enum: false,
            is_interface: false,
            enum_variants: Vec::new(),
            map_drop: None,
            release: None,
            sealed: None,
        };
        let data = Static { sym: format!("_{}_{suffix}", module.sym_prefix), elem: None, values: Vec::new() };
        Self { data, layout, ty: Type::Struct(Some(format!("m{}", module.id)), name.to_string()) }
    }

    /// A variable owns what it holds, like an `own` field.
    fn add(
        &mut self,
        name: &str,
        ty: Type,
        first: Vec<StaticValue>,
        structs: &HashMap<String, StructLayout>,
    ) -> ConstVal {
        let offset = self.layout.size_bytes;
        let is_part = matches!(&ty, Type::Enum(key, _) if structs.get(key).is_some_and(|l| !l.is_copyable))
            || ty.is_owning_struct(structs);
        if is_part || matches!(ty, Type::Pointer(_) | Type::Slice(_) | Type::Str) {
            self.layout.owned_fields.push((offset, ty.clone()));
            self.layout.is_copyable = false;
        }
        self.layout.size_bytes += first.len() * 8;
        self.layout.fields.push((name.to_string(), ty.clone(), offset));
        self.data.values.extend(first);
        ConstVal::Var { sym: self.data.sym.clone(), object: self.ty.clone(), ty, offset }
    }
}

/// Gives an array its place in static memory, its inner arrays first.
fn lay_out(sym: &str, elem: &Type, items: &Rc<[ConstVal]>, statics: &mut Vec<Static>) -> ConstVal {
    let values = items.iter().enumerate().map(|(i, item)| match item {
        ConstVal::Array { elem, items, sym: None } => {
            let inner = format!("{sym}_{i}");
            lay_out(&inner, elem, items, statics);
            StaticValue::Slice(inner)
        }
        ConstVal::Array { sym: Some(sym), .. } => StaticValue::Slice(sym.clone()),
        other => plain(other),
    });
    let values = values.collect();
    statics.push(Static { sym: sym.to_string(), elem: Some(elem.clone()), values });
    ConstVal::Array { elem: elem.clone(), items: items.clone(), sym: Some(sym.to_string()) }
}

fn plain(value: &ConstVal) -> StaticValue {
    match value {
        ConstVal::Int(n) | ConstVal::Enum(_, n) => StaticValue::Word(*n),
        ConstVal::U8(b) => StaticValue::Word(i64::from(*b)),
        ConstVal::Bool(b) => StaticValue::Word(i64::from(*b)),
        ConstVal::Narrow(_, n) => StaticValue::Word(*n),
        ConstVal::Float(x) => StaticValue::Word(x.to_bits() as i64),
        ConstVal::F32(x) => StaticValue::Word(i64::from((*x as f32).to_bits())),
        ConstVal::Str(text) => StaticValue::Text(text.clone()),
        ConstVal::Array { .. } | ConstVal::Var { .. } => unreachable!("not a plain value"),
    }
}

/// The integer type's constant with the lowest bits of `n`.
fn whole(ty: &Type, n: i64) -> ConstVal {
    match ty {
        Type::U8 => ConstVal::U8(n as u8),
        Type::Narrow(narrow) => ConstVal::Narrow(*narrow, narrow.wrap(n)),
        _ => ConstVal::Int(n),
    }
}

fn number(value: &ConstVal) -> Option<i128> {
    match value {
        ConstVal::Int(n) | ConstVal::Enum(_, n) => Some(i128::from(*n)),
        ConstVal::Narrow(narrow, n) => Some(Type::Narrow(*narrow).number(*n)),
        ConstVal::U8(b) => Some(i128::from(*b)),
        _ => None,
    }
}

fn widen(value: ConstVal) -> ConstVal {
    match value {
        ConstVal::Narrow(_, n) => ConstVal::Int(n),
        ConstVal::F32(x) => ConstVal::Float(x),
        other => other,
    }
}

struct Eval<'a> {
    module: &'a LoadedModule,
    consts: &'a HashMap<(usize, String), ConstVal>,
    enums: &'a HashMap<(usize, String), EnumDef>,
    /// Constants of the module without a value yet, and whether one was asked for.
    waiting: &'a VecDeque<&'a ConstDecl>,
    later: &'a Cell<bool>,
}

impl Eval<'_> {
    fn err(&self, code: &'static str, span: Span, message: impl Into<String>) -> CompileError {
        CompileError::with_span(code, &self.module.display_name, &self.module.source, span, message)
    }

    fn not_constant(&self, span: Span) -> CompileError {
        self.err("E0320", span, "const value must be a compile-time constant expression")
    }

    /// The type of a variable whose first value is computed at the start.
    fn declared_type(
        &self,
        decl: &ConstDecl,
        struct_exists: &HashMap<(usize, String), Span>,
    ) -> Result<Type, CompileError> {
        let Some(ty) = &decl.ty else {
            return Err(self
                .err("E0320", decl.span, format!("the variable '{}' needs a type", decl.name))
                .with_hint(format!("write it down, for example `let {}: *Vec<int> = new_vec();`", decl.name)));
        };
        let ty = resolve_type(self.module, ty, decl.span, struct_exists, self.enums, false)?;
        validate_value_type(self.module, &ty, decl.span, false)?;
        Ok(ty)
    }

    /// The value of a variable before the program starts.
    fn first_value(&self, decl: &ConstDecl, value: &ConstVal) -> Result<StaticValue, CompileError> {
        match value {
            ConstVal::Str(_) | ConstVal::Array { .. } => Err(self
                .err("E0320", decl.span, format!("the variable '{}' needs a type", decl.name))
                .with_hint(format!("write its type: `let {}: {} = ...;`", decl.name, value.ty()))),
            other => Ok(plain(other)),
        }
    }

    /// As in ordinary code, a written number takes the type of its place.
    fn fit(&self, value: ConstVal, want: &Type, expr: &Expr) -> Result<ConstVal, CompileError> {
        Ok(match (want, value) {
            (Type::U8 | Type::Narrow(_), ConstVal::Int(n)) => {
                let exact = if want.is_u64() { self.exact(expr) } else { None };
                whole(want, fit_whole(exact.unwrap_or(n.into()), want).map_err(|text| self.unfit(text, want, expr))?)
            }
            (Type::F32, ConstVal::Int(n)) if n.unsigned_abs() <= 1 << 24 => ConstVal::F32(n as f64),
            (Type::F32, ConstVal::Float(x)) => ConstVal::F32(fit_f32(x).map_err(|text| self.unfit(text, want, expr))?),
            (Type::Float, ConstVal::Int(n)) if n.unsigned_abs() <= 1 << 53 => ConstVal::Float(n as f64),
            (Type::Slice(elem), ConstVal::Array { items, sym: None, .. }) => {
                let parts = match &expr.kind {
                    ExprKind::ArrayLit { elems } => &elems[..],
                    _ => &[],
                };
                let fit = |(i, item): (usize, &ConstVal)| {
                    let at = parts.get(i).unwrap_or(expr);
                    let item = self.fit(item.clone(), elem, at)?;
                    if item.ty() == **elem {
                        return Ok(item);
                    }
                    let text = format!("array literal element expects '{elem}', found '{}'", item.ty());
                    Err(self.err("E0301", at.span, text))
                };
                let items = items.iter().enumerate().map(fit).collect::<Result<_, _>>()?;
                ConstVal::Array { elem: (**elem).clone(), items, sym: None }
            }
            (_, value) => value,
        })
    }

    /// The value of a number that is written out for a `u64`: up to 2^64, where
    /// an `int` would have wrapped.
    fn exact(&self, expr: &Expr) -> Option<i128> {
        let value = match &expr.kind {
            ExprKind::IntLit(n) => bits_or_smallest(*n, &self.module.source, expr.span),
            ExprKind::Unary { op: UnaryOp::Neg, expr } => -self.exact(expr)?,
            ExprKind::Unary { op: UnaryOp::BitNot, expr } => !self.exact(expr)?,
            ExprKind::Binary { op, lhs, rhs } => fold_whole(*op, self.exact(lhs)?, self.exact(rhs)?)?,
            _ => match self.expr(expr).ok()? {
                ConstVal::Int(n) => n.into(),
                _ => return None,
            },
        };
        in_64_bits(value, true)
    }

    fn unfit(&self, text: String, want: &Type, expr: &Expr) -> CompileError {
        self.err("E0301", expr.span, text).with_hint(range_hint(want))
    }

    fn known(&self, module: usize, name: &str, span: Span) -> Result<Option<ConstVal>, CompileError> {
        match self.consts.get(&(module, name.to_string())) {
            Some(ConstVal::Var { .. }) => Err(self.err("E0320", span, format!("'{name}' is a variable, not a constant"))),
            other => Ok(other.cloned()),
        }
    }

    fn expr(&self, expr: &Expr) -> Result<ConstVal, CompileError> {
        match &expr.kind {
            ExprKind::IntLit(v) => Ok(ConstVal::Int(*v)),
            ExprKind::FloatLit(v) => Ok(ConstVal::Float(*v)),
            ExprKind::BoolLit(b) => Ok(ConstVal::Bool(*b)),
            ExprKind::StrLit(s) => Ok(ConstVal::Str(s.clone())),
            ExprKind::Var(name) => {
                let imported = self.module.imported_symbols.get(name).map(|(module, _)| *module);
                for module in [Some(self.module.id), imported].into_iter().flatten() {
                    if let Some(value) = self.known(module, name, expr.span)? {
                        return Ok(value);
                    }
                }
                let is_later = self.waiting.iter().any(|decl| decl.name == *name);
                self.later.set(is_later);
                Err(self.err("E0320", expr.span, match is_later {
                    true => format!("the value of '{name}' depends on this constant"),
                    false => format!("unknown constant '{name}' in const expression"),
                }))
            }
            ExprKind::ArrayLit { elems } => self.array(elems, expr),
            ExprKind::FieldAccess { base, field } => self.field(base, field, expr),
            ExprKind::Index { base, index } => match (self.expr(base)?, self.expr(index)?) {
                (ConstVal::Array { items, .. }, ConstVal::Int(i)) => {
                    let item = usize::try_from(i).ok().and_then(|i| items.get(i));
                    item.cloned().ok_or_else(|| {
                        self.err("E0405", index.span, format!("index {i} is outside of the {} elements", items.len()))
                    })
                }
                _ => Err(self.not_constant(expr.span)),
            },
            ExprKind::Unary { op, expr: inner } => match (op, self.expr(inner)?) {
                (UnaryOp::Neg, ConstVal::Narrow(n, v)) if n.is_signed() => Ok(ConstVal::Narrow(n, n.wrap(-v))),
                (UnaryOp::BitNot, ConstVal::Narrow(n, v)) => Ok(ConstVal::Narrow(n, n.wrap(!v))),
                (UnaryOp::Neg, ConstVal::F32(x)) => Ok(ConstVal::F32(-x)),
                (UnaryOp::Neg, ConstVal::Int(n)) => Ok(ConstVal::Int(n.wrapping_neg())),
                (UnaryOp::Neg, ConstVal::Float(f)) => Ok(ConstVal::Float(-f)),
                (UnaryOp::BitNot, ConstVal::Int(n)) => Ok(ConstVal::Int(!n)),
                (UnaryOp::Not, ConstVal::Bool(b)) => Ok(ConstVal::Bool(!b)),
                _ => Err(self.err("E0320", expr.span, "invalid unary operator in const expression")),
            },
            ExprKind::Binary { op, lhs, rhs } => self.binary(*op, (self.expr(lhs)?, lhs), (self.expr(rhs)?, rhs), expr.span),
            ExprKind::Cast { expr: inner, target_ty } => match (self.expr(inner)?, target_ty) {
                (val, ty) if val.ty() == *ty => Ok(val),
                (ConstVal::Float(x) | ConstVal::F32(x), ty) if ty.is_integer() => Ok(whole(ty, if ty.is_u64() { x as u64 as i64 } else { x as i64 })),
                (ConstVal::Float(x) | ConstVal::F32(x), Type::F32) => Ok(ConstVal::F32(f64::from(x as f32))),
                (ConstVal::F32(x), Type::Float) => Ok(ConstVal::Float(x)),
                (ConstVal::Bool(b), ty) if ty.is_integer() => Ok(whole(ty, i64::from(b))),
                (value, ty) if ty.is_numeric() && number(&value).is_some() => {
                    let n = number(&value).unwrap_or_default();
                    Ok(match ty {
                        Type::Float => ConstVal::Float(n as f64),
                        Type::F32 => ConstVal::F32(f64::from(n as f32)),
                        _ => whole(ty, n as i64),
                    })
                }
                _ => Err(self.err("E0320", expr.span, format!("a const expression cannot cast to '{target_ty}'"))),
            },
            _ => Err(self.not_constant(expr.span)),
        }
    }

    /// The first element gives the type, unless a later number is a float.
    fn array(&self, elems: &[Expr], expr: &Expr) -> Result<ConstVal, CompileError> {
        let items = elems.iter().map(|e| self.expr(e)).collect::<Result<Vec<_>, _>>()?;
        let elem = match items.iter().find(|item| matches!(item, ConstVal::Float(_) | ConstVal::F32(_) | ConstVal::Narrow(..))).or(items.first()) {
            Some(item) => item.ty(),
            None => Type::Int,
        };
        let array = ConstVal::Array { elem: elem.clone(), items: items.into(), sym: None };
        self.fit(array, &Type::Slice(Box::new(elem)), expr)
    }

    /// `alias.NAME`, `Enum.Variant`, `alias.Enum.Variant` or `TABLE.len`.
    fn field(&self, base: &Expr, field: &str, expr: &Expr) -> Result<ConstVal, CompileError> {
        let def = match &base.kind {
            ExprKind::Var(name) => {
                if let Some(value) = self.module.imports.get(name).map(|m| self.known(*m, field, expr.span)).transpose()? {
                    return value.ok_or_else(|| self.not_constant(expr.span));
                }
                let imported = self.module.imported_symbols.get(name).map(|(module, _)| *module);
                let find = |module: usize| self.enums.get(&(module, name.clone()));
                find(self.module.id).or_else(|| imported.and_then(find))
            }
            ExprKind::FieldAccess { base: alias, field: name } => match &alias.kind {
                ExprKind::Var(alias) => {
                    self.module.imports.get(alias).and_then(|module| self.enums.get(&(*module, name.clone())))
                }
                _ => None,
            },
            _ => None,
        };
        if let Some(def) = def.filter(|def| !def.is_data) {
            let Some((_, tag)) = def.variants.iter().find(|(name, _)| name == field) else {
                return Err(self.err("E0313", expr.span, format!("enum '{}' has no variant '{field}'", def.display_name)));
            };
            return Ok(ConstVal::Enum(Type::Enum(def.canonical_key.clone(), def.display_name.clone()), *tag));
        }
        if def.is_none() && field == "len" {
            match self.expr(base)? {
                ConstVal::Array { items, .. } => return Ok(ConstVal::Int(items.len() as i64)),
                ConstVal::Str(text) => return Ok(ConstVal::Int(text.split('\0').next().map_or(0, str::len) as i64)),
                _ => {}
            }
        }
        Err(self.not_constant(expr.span))
    }

    fn binary(
        &self,
        op: BinOp,
        (a, left): (ConstVal, &Expr),
        (b, right): (ConstVal, &Expr),
        span: Span,
    ) -> Result<ConstVal, CompileError> {
        use ConstVal::{Bool, Float, Int, Str, U8};
        // As in ordinary code, the other operand gives a number its type.
        let (a, b) = match (a, b) {
            (Int(a), Float(b)) => (Float(a as f64), Float(b)),
            (Float(a), Int(b)) => (Float(a), Float(b as f64)),
            (U8(a), Int(b @ 0..=255)) => (U8(a), U8(b as u8)),
            (Int(a @ 0..=255), U8(b)) => (U8(a as u8), U8(b)),
            (value @ (ConstVal::Narrow(..) | ConstVal::F32(_)), other) => {
                let ty = value.ty();
                let other = self.fit(other, &ty, right)?;
                (value, other)
            }
            (other, value @ (ConstVal::Narrow(..) | ConstVal::F32(_))) => {
                let ty = value.ty();
                (self.fit(other, &ty, left)?, value)
            }
            other => other,
        };
        let packed = a.ty();
        if let (ConstVal::Narrow(_, x), ConstVal::Narrow(_, y), true) = (&a, &b, packed.is_u64() && b.ty().is_u64()) {
            let source = &self.module.source;
            if is_written(left, source) && is_written(right, source) {
                if let Some(result) = fold_u64(op, *x, *y) {
                    let n = result.map_err(|text| self.err("E0301", span, text).with_hint(WRAPS))?;
                    return Ok(whole(&packed, n));
                }
            }
        }
        if let (ConstVal::Narrow(n, x), ConstVal::Narrow(m, y)) = (&a, &b) {
            let (x, y) = (*x as u64, *y as u64);
            match op {
                _ if !packed.is_u64() || n != m => {}
                BinOp::Div | BinOp::Mod if y == 0 => {}
                BinOp::Div => return Ok(whole(&packed, (x / y) as i64)),
                BinOp::Mod => return Ok(whole(&packed, (x % y) as i64)),
                BinOp::Shr => return Ok(whole(&packed, x.wrapping_shr(y as u32) as i64)),
                BinOp::Lt => return Ok(Bool(x < y)),
                BinOp::Lte => return Ok(Bool(x <= y)),
                BinOp::Gt => return Ok(Bool(x > y)),
                BinOp::Gte => return Ok(Bool(x >= y)),
                _ => {}
            }
        }
        if packed == b.ty() && matches!(packed, Type::Narrow(_) | Type::F32) {
            let result = self.binary(op, (widen(a), left), (widen(b), right), span)?;
            return Ok(match result {
                Int(n) => whole(&packed, n),
                Float(x) => ConstVal::F32(f64::from(x as f32)),
                other => other,
            });
        }
        let order = match (&a, &b) {
            (Int(a), Int(b)) => a.partial_cmp(b),
            (U8(a), U8(b)) => a.partial_cmp(b),
            (Float(a), Float(b)) => a.partial_cmp(b),
            _ => None,
        };
        let numbers = matches!((&a, &b), (Int(_), Int(_)) | (U8(_), U8(_)) | (Float(_), Float(_)));
        match op {
            BinOp::Lt if numbers => return Ok(Bool(order.is_some_and(|o| o.is_lt()))),
            BinOp::Lte if numbers => return Ok(Bool(order.is_some_and(|o| o.is_le()))),
            BinOp::Gt if numbers => return Ok(Bool(order.is_some_and(|o| o.is_gt()))),
            BinOp::Gte if numbers => return Ok(Bool(order.is_some_and(|o| o.is_ge()))),
            _ => {}
        }
        if let (BinOp::Eq | BinOp::Neq, true) = (op, a.ty() == b.ty()) {
            let same = match (&a, &b) {
                (Str(a), Str(b)) => Some(a == b),
                (Bool(a), Bool(b)) => Some(a == b),
                (ConstVal::Enum(_, a), ConstVal::Enum(_, b)) => Some(a == b),
                _ if numbers => Some(order.is_some_and(|o| o.is_eq())),
                _ => None,
            };
            if let Some(same) = same {
                return Ok(Bool(same == (op == BinOp::Eq)));
            }
        }
        let unsupported = |kind: &str| Err(self.err("E0320", span, format!("unsupported {kind}operator in const expression")));
        match (a, b) {
            (Str(a), Str(b)) if op == BinOp::Add => Ok(Str(a + &b)),
            (Bool(a), Bool(b)) => match op {
                BinOp::And => Ok(Bool(a && b)),
                BinOp::Or => Ok(Bool(a || b)),
                _ => unsupported(""),
            },
            (Float(a), Float(b)) => Ok(Float(match op {
                BinOp::Add => a + b,
                BinOp::Sub => a - b,
                BinOp::Mul => a * b,
                BinOp::Div => a / b,
                _ => return unsupported("float "),
            })),
            (Int(a), Int(b)) => Ok(Int(match op {
                BinOp::Add => a.wrapping_add(b),
                BinOp::Sub => a.wrapping_sub(b),
                BinOp::Mul => a.wrapping_mul(b),
                BinOp::Div if b != 0 => a.wrapping_div(b),
                BinOp::Mod if b != 0 => a.wrapping_rem(b),
                BinOp::Div | BinOp::Mod => return Err(self.err("E0320", right.span, "division by zero in const expression")),
                BinOp::BitAnd => a & b,
                BinOp::BitOr => a | b,
                BinOp::BitXor => a ^ b,
                BinOp::Shl => a.wrapping_shl(b as u32),
                BinOp::Shr => a.wrapping_shr(b as u32),
                _ => return unsupported("binary "),
            })),
            _ => Err(self.err("E0320", span, "type mismatch in const expression")),
        }
    }
}
