//! Runs a contract over sets of possible values and stops at the first effect
//! that something outside of the contract could see.
//!
//! Memory that existed before the contract is "outer"; everything read from it
//! is outer too. Memory the contract creates is fresh. What fresh memory holds
//! is kept by field and by element type for all objects together, so that no
//! aliasing between them can be missed. Sets only grow, and a contract is
//! repeated until none does.
use std::collections::{HashMap, HashSet};

use crate::prover::walk::parts;
use crate::sema::ir::{StructLayout, TExpr, TExprKind, TFunction};
use crate::syntax::ast::{BinOp, Type, TUPLE};

use super::program::Index;
use super::value::{container, leads_somewhere, origin_of, Origin, Val};

/// An effect that a contract may not have.
pub(super) struct Effect {
    pub what: String,
    pub file: String,
    pub line: usize,
    /// The functions around it, from the contract inwards.
    pub path: Vec<String>,
}

pub(super) type Checked<T> = Result<T, Effect>;

#[derive(PartialEq, Eq, Hash)]
pub(super) enum Cell {
    Field(String, usize),
    Element(Type),
}

/// Argument lists a function is followed with one by one. More are joined.
pub(super) const MOST_CONTEXTS: usize = 12;

#[derive(Default)]
pub(super) struct Contexts {
    pub results: HashMap<Vec<Val>, Val>,
    pub joined: Option<Vec<Val>>,
}

pub(super) struct Eval<'a> {
    pub(super) program: &'a Index<'a>,
    pub(super) held: HashMap<Cell, Val>,
    /// Structs and enums that were copied from outer memory into fresh memory.
    copied: HashSet<String>,
    /// Fresh memory was read or written as another type: all of it is unknown.
    pub(super) mixed: bool,
    pub(super) calls: HashMap<&'a str, Contexts>,
    /// The calls seen in this round.
    pub(super) seen: HashSet<(&'a str, Vec<Val>)>,
    pub(super) path: Vec<&'a TFunction>,
    file: &'a str,
    pub(super) changed: bool,
}

/// The variables of the running function. A contract itself has none: all it
/// names existed before.
pub(super) struct Frame {
    pub slots: Option<Vec<Val>>,
    pub result: Val,
    pub grew: bool,
}

impl Frame {
    fn slot(&self, slot: usize) -> Val {
        self.slots.as_ref().map_or_else(Val::top, |slots| slots[slot].clone())
    }
}

/// The first effect of a contract in `file`.
pub(super) fn find_effect<'a>(program: &'a Index<'a>, file: &'a str, contract: &'a TExpr) -> Option<Effect> {
    if program.is_quiet(contract) {
        return None;
    }
    let mut eval = Eval {
        program,
        held: HashMap::new(),
        copied: HashSet::new(),
        mixed: false,
        calls: HashMap::new(),
        seen: HashSet::new(),
        path: Vec::new(),
        file,
        changed: false,
    };
    loop {
        eval.changed = false;
        eval.seen.clear();
        let mut frame = Frame { slots: None, result: Val::default(), grew: false };
        if let Err(effect) = eval.expr(contract, &mut frame) {
            return Some(effect);
        }
        if !eval.changed {
            return None;
        }
    }
}

impl<'a> Eval<'a> {
    pub(super) fn layouts(&self) -> &'a HashMap<String, StructLayout> {
        &self.program.checked.struct_layouts
    }

    pub(super) fn refuse<T>(&self, what: String, line: usize) -> Checked<T> {
        Err(Effect {
            what,
            file: self.path.last().map_or(self.file, |f| f.file.as_str()).to_string(),
            line,
            path: self.path.iter().map(|f| f.name.clone()).collect(),
        })
    }

    // Fresh memory

    pub(super) fn put(&mut self, cell: Cell, value: &Val) {
        self.changed |= self.held.entry(cell).or_default().join(value);
    }

    /// Notes that fresh memory now has a copy of an outer value of this type:
    /// its fields lead to outer memory although the place itself is fresh.
    pub(super) fn copy_in(&mut self, ty: &Type, value: &Val) {
        if value.outer && matches!(ty, Type::Struct(..) | Type::Enum(..)) {
            match container(ty) {
                Some(key) => self.changed |= self.copied.insert(key),
                None => self.mix(),
            }
        }
    }

    pub(super) fn mix(&mut self) {
        self.changed |= !self.mixed;
        self.mixed = true;
    }

    fn get(&self, base: &Val, cell: Option<Cell>) -> Val {
        let Some(cell) = cell.filter(|_| !base.outer && !self.mixed) else { return Val::top() };
        if matches!(&cell, Cell::Field(key, _) if self.copied.contains(key)) {
            return Val::top();
        }
        let mut value = self.held.get(&cell).cloned().unwrap_or_default();
        // New memory is zero, and so is a place after a `move`.
        if let Some(tags) = &mut value.tags {
            tags.insert(0);
        }
        value
    }

    /// Does this field, element or variable lie in outer memory? It may still
    /// hold outer values if it does not.
    fn is_outer_place(&mut self, place: &'a TExpr, frame: &mut Frame) -> Checked<bool> {
        match &place.kind {
            TExprKind::LoadLocal(_) => Ok(frame.slots.is_none()),
            TExprKind::FuncRef { .. } => Ok(true),
            TExprKind::FieldLoad { base, .. } => self.leads_outside(base, frame),
            TExprKind::IndexLoad { base, index, .. } => {
                self.expr(index, frame)?;
                Ok(self.expr(base, frame)?.outer)
            }
            TExprKind::Cast { expr, .. } if is_aggregate(&expr.ty, self.layouts()) => self.is_outer_place(expr, frame),
            _ => {
                self.expr(place, frame)?;
                Ok(false)
            }
        }
    }

    /// Does a field of `base` lie in outer memory?
    pub(super) fn leads_outside(&mut self, base: &'a TExpr, frame: &mut Frame) -> Checked<bool> {
        if is_aggregate(&base.ty, self.layouts()) {
            self.is_outer_place(base, frame)
        } else {
            Ok(self.expr(base, frame)?.outer)
        }
    }

    // Expressions

    pub(super) fn expr(&mut self, e: &'a TExpr, frame: &mut Frame) -> Checked<Val> {
        let value = self.value(e, frame)?;
        Ok(if leads_somewhere(&e.ty, self.layouts()) { value } else { Val::default() })
    }

    fn value(&mut self, e: &'a TExpr, frame: &mut Frame) -> Checked<Val> {
        if let Some(place) = e.taken_place() {
            if self.is_outer_place(place, frame)? {
                return self.refuse("moves a value out of memory that it did not create".to_string(), e.span.line);
            }
            return self.expr(place, frame);
        }
        Ok(match &e.kind {
            // Text in the program is as shared as anything outside.
            TExprKind::StrLit(_) | TExprKind::EncryptedStr { .. } => Val { outer: true, ..Val::default() },
            TExprKind::LoadLocal(slot) | TExprKind::Move { slot } => frame.slot(*slot),
            TExprKind::FuncRef { target_sym } if matches!(e.ty, Type::Fn { .. }) => Val::function(target_sym),
            TExprKind::FuncRef { .. } => Val::top(),
            TExprKind::FieldLoad { base, offset, .. } => {
                let from = self.expr(base, frame)?;
                self.get(&from, container(&base.ty).map(|key| Cell::Field(key, *offset)))
            }
            TExprKind::IndexLoad { base, index, elem_ty, .. } => {
                self.expr(index, frame)?;
                let from = self.expr(base, frame)?;
                self.get(&from, Some(Cell::Element(elem_ty.clone())))
            }
            TExprKind::SlicePtr { slice } => {
                Val { origin: origin_of(&slice.ty, self.layouts()), ..self.expr(slice, frame)? }
            }
            TExprKind::Cast { expr, from_ty, to_ty } => self.cast(expr, from_ty, to_ty, frame)?,
            TExprKind::ArrayLit { elem_ty, elems, .. } => {
                for elem in elems {
                    let value = self.expr(elem, frame)?;
                    self.give_element(elem_ty, &value, elem.span.line)?;
                    self.put(Cell::Element(elem_ty.clone()), &value);
                    self.copy_in(elem_ty, &value);
                }
                Val::default()
            }
            TExprKind::NewStruct { struct_key, field_inits, .. } => self.new_struct(e, struct_key, field_inits, frame)?,
            TExprKind::BuiltinPrint { .. } => return self.refuse("prints".to_string(), e.span.line),
            TExprKind::BuiltinFree { ptr_expr, .. } => {
                if self.expr(ptr_expr, frame)?.outer {
                    return self.refuse("frees memory that it did not create".to_string(), e.span.line);
                }
                Val::default()
            }
            TExprKind::Call { target_sym, callee_key, args, .. } => {
                let values = self.args(args, self.program.param_types(callee_key), frame)?;
                self.call(callee_key, target_sym, args, values, e.span.line)?
            }
            TExprKind::CallIndirect { callee, args } => {
                let to = self.expr(callee, frame)?;
                let params = if let Type::Fn { params, .. } = &callee.ty { params.as_slice() } else { &[] };
                let values = self.args(args, params, frame)?;
                self.call_value(&callee.ty, &to, args, values, e.span.line)?
            }
            _ => {
                let mut inner = Vec::new();
                parts(e, &mut |part| inner.push(part));
                for part in inner {
                    self.expr(part, frame)?;
                }
                Val::default()
            }
        })
    }

    /// The arguments of a call. A method that takes `*T` gets the address of a
    /// struct that is stored by value, and no cast says so.
    fn args(&mut self, args: &'a [TExpr], params: &[Type], frame: &mut Frame) -> Checked<Vec<Val>> {
        let mut values = Vec::with_capacity(args.len());
        for (i, arg) in args.iter().enumerate() {
            let is_place = is_aggregate(&arg.ty, self.layouts())
                && !params.get(i).is_some_and(|param| is_aggregate(param, self.layouts()));
            values.push(if is_place { self.address(arg, frame)? } else { self.expr(arg, frame)? });
        }
        Ok(values)
    }

    /// The address of a struct or an enum that is stored by value.
    fn address(&mut self, place: &'a TExpr, frame: &mut Frame) -> Checked<Val> {
        let value = self.expr(place, frame)?;
        let outer = self.is_outer_place(place, frame)?;
        if !outer {
            self.copy_in(&place.ty, &value);
        }
        Ok(Val { outer, origin: Origin::Of(place.ty.clone()), ..Val::default() })
    }

    fn new_struct(
        &mut self,
        e: &'a TExpr,
        key: &str,
        fields: &'a [(usize, Type, TExpr)],
        frame: &mut Frame,
    ) -> Checked<Val> {
        let is_enum = e.ty.is_data_enum_with(self.layouts());
        let mut made = if is_enum { Val { tags: None, ..Val::default() } } else { Val::default() };
        for (offset, ty, init) in fields {
            if let (true, 0, TExprKind::IntLit(tag)) = (is_enum, offset, &init.kind) {
                made = Val::tagged(*tag);
            }
            let value = self.expr(init, frame)?;
            // An enum that borrows its payload does not free it.
            if !is_enum && self.owns_field(&e.ty, *offset) {
                self.give(ty, &value, init.span.line).map_err(|effect| match &e.ty {
                    Type::Struct(_, name) if name.starts_with(TUPLE) => Effect {
                        what: format!("puts a '{ty}' that it did not create into a tuple, which owns and frees it"),
                        ..effect
                    },
                    _ => effect,
                })?;
            }
            self.put(Cell::Field(container(&e.ty).unwrap_or_else(|| key.to_string()), *offset), &value);
            self.copy_in(ty, &value);
        }
        Ok(made)
    }

    fn cast(&mut self, expr: &'a TExpr, from: &Type, to: &Type, frame: &mut Frame) -> Checked<Val> {
        let layouts = self.layouts();
        if is_aggregate(from, layouts) {
            return if is_aggregate(to, layouts) { self.expr(expr, frame) } else { self.address(expr, frame) };
        }
        let value = self.expr(expr, frame)?;
        if !leads_somewhere(to, layouts) {
            return Ok(value);
        }
        if !leads_somewhere(from, layouts) && !matches!(from, Type::Null) {
            return match moved_address(expr) {
                Some(pointer) => self.cast(pointer, &pointer.ty, &Type::Ptr, frame),
                None => Ok(Val::top()),
            };
        }
        let origin = if *from == Type::Ptr { value.origin.clone() } else { origin_of(from, layouts) };
        if matches!(expr.kind, TExprKind::NullLit) || from == to || *to == Type::Ptr {
            return Ok(Val { origin, ..value });
        }
        if matches!(to, Type::Fn { .. }) && !matches!(from, Type::Fn { .. }) {
            return Ok(Val::top());
        }
        let wanted = origin_of(to, layouts);
        if !value.outer && origin != wanted && !matches!(origin, Origin::Nothing | Origin::Flat) && wanted != Origin::Flat {
            self.mix();
        }
        Ok(Val { origin: wanted, ..value })
    }
}

fn is_aggregate(ty: &Type, layouts: &HashMap<String, StructLayout>) -> bool {
    ty.is_value_aggregate(layouts)
}

/// The pointer in `(p as int + n) as ptr`, which `__qed_offset` makes.
fn moved_address(e: &TExpr) -> Option<&TExpr> {
    match &e.kind {
        TExprKind::Cast { expr, from_ty, .. }
            if matches!(from_ty, Type::Ptr | Type::Pointer(_) | Type::Str) && e.ty == Type::Int =>
        {
            Some(expr)
        }
        TExprKind::Binary { op: BinOp::Add, lhs, rhs, .. } => match (moved_address(lhs), moved_address(rhs)) {
            (Some(pointer), None) => Some(pointer),
            _ => None,
        },
        _ => None,
    }
}
