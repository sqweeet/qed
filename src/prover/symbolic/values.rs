//! New unknowns, parameters, string lengths and casts.
use crate::prover::linear::{Form, LinExpr};
use crate::prover::solver::{Origin, Symbol};
use crate::sema::ir::TFunction;
use crate::syntax::ast::{BinOp, Type};

use super::objects::Identity;
use super::{FnVerifier, MachineInt, SymState, SymVal};

/// No target gives a process more address space than this. An allocation that
/// does not fit traps, so a live string or slice is always smaller.
pub(super) const MAX_BYTES: i128 = 1 << 47;

/// Pointer fields of a parameter are followed this deep before the body runs.
const PARAM_DEPTH: usize = 2;
/// And not beyond this many objects: with twenty pointers in each struct even
/// two steps lead to thousands.
const PARAM_OBJECTS: usize = 200;

/// How a counterexample calls a field. The parts of a tuple are `_0`, `_1`
/// inside of the compiler and `t.0`, `t.1` in the language.
pub(in crate::prover) fn part_name(owner: &str, field: &str) -> String {
    let part = field.strip_prefix('_').filter(|rest| !rest.is_empty() && rest.bytes().all(|b| b.is_ascii_digit()));
    format!("{owner}.{}", part.unwrap_or(field))
}

impl FnVerifier<'_> {
    pub(super) fn symbol(&mut self, name: String, range: (i128, i128), origin: Origin) -> LinExpr {
        LinExpr::var(self.solver.add_symbol(Symbol { name, range, origin }))
    }

    pub(super) fn elem_bytes(&self, ty: &Type) -> i128 {
        ty.size_bytes_with(&self.world.layouts).max(1) as i128
    }

    /// Any value of the type.
    pub(super) fn fresh(&mut self, name: String, ty: &Type, origin: Origin) -> SymVal {
        match ty {
            ty if ty.is_integer() => SymVal::Lin(self.symbol(name, MachineInt::of(ty).bounds(), origin)),
            Type::Enum(_, _) if !ty.is_data_enum_with(&self.world.layouts) => {
                let range = self.world.enums.range(ty).unwrap_or(MachineInt::I64.bounds());
                SymVal::Lin(self.symbol(name, range, origin))
            }
            Type::Slice(elem) => {
                let range = (0, MAX_BYTES / self.elem_bytes(elem));
                SymVal::Slice(self.symbol(format!("{name}.len"), range, origin))
            }
            Type::Str => SymVal::Str(self.new_string(None)),
            Type::Pointer(inner) => match self.world.struct_id(inner) {
                Some(id) => SymVal::Obj(self.new_object(id, Identity::Unknown { held: false })),
                None => SymVal::Opaque,
            },
            Type::Struct(_, _) => match self.world.struct_id(ty) {
                Some(id) => SymVal::Obj(self.new_object(id, Identity::New)),
                None => SymVal::Opaque,
            },
            _ => SymVal::Opaque,
        }
    }

    /// Any value that the field of a struct can have.
    pub(super) fn fresh_field(&mut self, name: String, obj: usize, offset: usize, ty: &Type, origin: Origin) -> SymVal {
        if *ty == Type::Int && self.world.is_natural(self.objects[obj].ty, offset) {
            return SymVal::Lin(self.symbol(name, (0, MachineInt::I64.bounds().1), origin));
        }
        self.fresh(name, ty, origin)
    }

    /// The value of a parameter. A model may choose it freely, so everything
    /// about it is named for the counterexample.
    pub(super) fn parameter(
        &mut self,
        state: &mut SymState,
        name: &str,
        ty: &Type,
        identity: Identity,
        depth: usize,
        origin: Origin,
    ) -> SymVal {
        let (target, inline) = match ty {
            Type::Pointer(inner) if depth == 0 => (&**inner, false),
            Type::Pointer(inner)
                if depth <= PARAM_DEPTH && self.entry_objects.len() < PARAM_OBJECTS =>
            {
                (&**inner, false)
            }
            _ => (ty, true),
        };
        let Some(id) = self.world.struct_id(target) else {
            let val = self.fresh(name.to_string(), ty, origin);
            if let SymVal::Str(id) = val {
                let len = self.symbol(format!("{name}.len"), (0, MAX_BYTES - 1), origin);
                state.text.insert(id, len.clone());
                state.room.insert(id, len);
            }
            return val;
        };
        let obj = self.new_object(id, identity);
        self.entry_objects.insert(obj);
        self.parameter_fields(state, name, obj, depth + usize::from(!inline));
        SymVal::Obj(obj)
    }

    fn parameter_fields(&mut self, state: &mut SymState, name: &str, obj: usize, depth: usize) {
        let ty = self.objects[obj].ty;
        for (field, ty, offset) in self.world.structs[ty].fields.clone() {
            let name = part_name(name, &field);
            if let Some(inner) = self.world.struct_id(&ty) {
                let inner = self.inline_object(obj, offset, inner);
                self.parameter_fields(state, &name, inner, depth);
                continue;
            }
            let identity = Identity::Unknown { held: true };
            let val = match ty {
                Type::Int => self.fresh_field(name, obj, offset, &ty, Origin::Field),
                _ => self.parameter(state, &name, &ty, identity, depth, Origin::Field),
            };
            if !matches!(val, SymVal::Opaque) {
                state.fields.insert((obj, offset), val);
            }
        }
    }

    pub(super) fn parameters(&mut self, state: &mut SymState, func: &TFunction) {
        for (name, slot, ty) in &func.params {
            let identity = match ty {
                Type::Pointer(_) => Identity::Unknown { held: true },
                _ => Identity::New,
            };
            let val = self.parameter(state, name, ty, identity, 0, Origin::Free);
            state.env.insert(*slot, val);
        }
    }

    // ---- strings ----

    /// `literal` is the length of a constant, whose bytes never change.
    pub(super) fn new_string(&mut self, literal: Option<usize>) -> usize {
        self.strings.push(literal);
        self.strings.len() - 1
    }

    pub(super) fn literal(&mut self, text: &str) -> SymVal {
        let len = text.bytes().position(|b| b == 0).unwrap_or(text.len());
        SymVal::Str(self.new_string(Some(len)))
    }

    /// The current length. Two reads agree until some code may write bytes.
    pub(super) fn text_len(&mut self, state: &mut SymState, val: &SymVal) -> LinExpr {
        let SymVal::Str(id) = val else {
            return self.symbol("__qed_str_len".into(), (0, MAX_BYTES - 1), Origin::Lost);
        };
        if let Some(len) = self.strings[*id] {
            return LinExpr::constant(len as i128);
        }
        if let Some(len) = state.text.get(id) {
            return len.clone();
        }
        let len = self.symbol("__qed_str_len".into(), (0, MAX_BYTES - 1), Origin::Lost);
        state.text.insert(*id, len.clone());
        state.room.entry(*id).or_insert_with(|| len.clone());
        len
    }

    // ---- casts ----

    /// `e` plus or minus the number of values of the type, if that is always
    /// what wrapping gives.
    fn one_turn(&mut self, e: &LinExpr, state: &SymState, width: MachineInt) -> Option<LinExpr> {
        let (min, max) = width.bounds();
        let turn = LinExpr::constant(max - min + 1);
        [e.sub(&turn), e.add(&turn)].into_iter().flatten().find(|turned| self.in_range(turned, state, width))
    }

    pub(super) fn cast(&mut self, state: &mut SymState, val: SymVal, from: &Type, to: &Type) -> SymVal {
        let whole = |ty: &Type| ty.is_integer() || matches!(ty, Type::Enum(_, _));
        if from == to {
            return val;
        }
        if whole(from) && whole(to) {
            let width = MachineInt::of(to);
            // Two types of 64 bits hold different numbers, but a difference has
            // the same bits in both.
            let is_u64 = MachineInt::of(from) == MachineInt::U64;
            let narrow = width != MachineInt::I64 || is_u64;
            if let SymVal::Diff(d, MachineInt::I64 | MachineInt::U64) = &val {
                if matches!(width, MachineInt::I64 | MachineInt::U64) {
                    return SymVal::Diff(d.clone(), width);
                }
            }
            return match val {
                SymVal::Lin(e) if !narrow || self.in_range(&e, state, width) => SymVal::Lin(e),
                SymVal::Lin(e) if e.as_const().is_some() => {
                    SymVal::Lin(LinExpr::constant(width.wrap(e.constant)))
                }
                // One turn away from the range, the result is still exact.
                // Otherwise the same number gives the same bits each time.
                SymVal::Lin(e) => match self.one_turn(&e, state, width) {
                    Some(turned) => SymVal::Lin(turned),
                    None => self.wrapped(BinOp::Add, width, e, LinExpr::constant(0)),
                },
                SymVal::Diff(..) if !narrow => val,
                _ if narrow || MachineInt::of(from) != MachineInt::I64 => {
                    let range = if narrow { width } else { MachineInt::of(from) }.bounds();
                    SymVal::Lin(self.symbol("__qed_cast".into(), range, Origin::Lost))
                }
                _ => SymVal::Opaque,
            };
        }
        if *from == Type::Bool {
            return match val {
                SymVal::Bool(Form::True) => SymVal::Lin(LinExpr::constant(1)),
                SymVal::Bool(Form::False) => SymVal::Lin(LinExpr::constant(0)),
                _ => SymVal::Lin(self.symbol("__qed_flag".into(), (0, 1), Origin::Lost)),
            };
        }
        if matches!(val, SymVal::Null) {
            return val;
        }
        match (from, to) {
            (Type::Str, Type::Ptr | Type::Pointer(_)) => {
                let len = self.text_len(state, &val);
                let len = match &val {
                    SymVal::Str(id) => state.room.get(id).cloned().unwrap_or(len),
                    _ => len,
                };
                len.offset(1).map_or(SymVal::NonNull, |bytes| SymVal::Raw { bytes, exact: false })
            }
            (Type::Ptr | Type::Pointer(_), Type::Str) => {
                self.expose(state, &val);
                SymVal::Str(self.new_string(None))
            }
            (Type::Ptr | Type::Pointer(_), Type::Pointer(_)) | (Type::Pointer(_), Type::Ptr) => {
                self.expose(state, &val);
                match val {
                    SymVal::Raw { .. } | SymVal::NonNull => val,
                    _ => self.fresh("__qed_cast".into(), to, Origin::Lost),
                }
            }
            _ => SymVal::Opaque,
        }
    }
}
