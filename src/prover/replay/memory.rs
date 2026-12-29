//! Objects as cells by byte offset. The address of an inline struct is the
//! object that contains it and an offset.
use std::rc::Rc;

use crate::prover::hash::HashMap;
use crate::sema::ir::StructLayout;
use crate::syntax::ast::Type;

use super::{Machine, Run, Stop};

#[derive(Debug, Clone)]
pub(super) enum Value {
    /// Also a byte and an enum without payloads.
    Int(i64),
    Float(f64),
    Bool(bool),
    Null,
    /// A pointer, or the place of a struct that is stored by value.
    Address(usize, usize),
    Slice(usize, i64),
    Str(Rc<[u8]>),
    /// Not known. Only copying it is fine.
    Unset,
}

/// What a cell holds that was never written.
#[derive(Debug, Clone, Copy)]
pub(super) enum Kind {
    Zero,
    /// Elements of a slice the function was given.
    Input(i64),
    Unset,
}

#[derive(Default)]
pub(super) struct Memory {
    objects: Vec<(Kind, HashMap<usize, Value>)>,
    /// The bytes of raw buffers. Of anything else only the start is known.
    raw: HashMap<usize, usize>,
}

impl Memory {
    pub(super) fn allocate(&mut self, kind: Kind) -> usize {
        self.objects.push((kind, HashMap::default()));
        self.objects.len() - 1
    }

    pub(super) fn set_size(&mut self, obj: usize, bytes: usize) {
        self.raw.insert(obj, bytes);
    }

    /// The offset of `p[index]`. Where no check guards a raw pointer, a wrong
    /// index does anything at all.
    pub(super) fn element(&self, (obj, start): (usize, usize), index: i64, size: usize) -> Run<(usize, usize)> {
        let index = usize::try_from(index).map_err(|_| Stop::Unknown)?;
        let end = index.checked_add(1).and_then(|n| n.checked_mul(size)).ok_or(Stop::Unknown)?;
        let inside = self.raw.get(&obj).is_some_and(|&bytes| start + end <= bytes);
        if inside || index == 0 { Ok((obj, start + index * size)) } else { Err(Stop::Unknown) }
    }
}

impl Machine<'_> {
    pub(super) fn size(&self, ty: &Type) -> usize {
        ty.size_bytes_with(self.world.layouts).max(1)
    }

    pub(super) fn is_inline(&self, ty: &Type) -> bool {
        ty.is_value_aggregate(self.world.layouts)
    }

    fn layout(&self, ty: &Type) -> Run<&StructLayout> {
        let layout = match ty {
            Type::Struct(Some(m), name) => self.world.layouts.get(&format!("{m}::{name}")),
            Type::Enum(key, _) => self.world.layouts.get(key),
            _ => None,
        };
        layout.ok_or(Stop::Unknown)
    }

    pub(super) fn load(&self, (obj, offset): (usize, usize), ty: &Type) -> Value {
        if self.is_inline(ty) {
            return Value::Address(obj, offset);
        }
        let (kind, cells) = &self.memory.objects[obj];
        if let Some(value) = cells.get(&offset) {
            return value.clone();
        }
        let number = match kind {
            Kind::Zero => 0,
            Kind::Input(rest) => *rest,
            Kind::Unset => return Value::Unset,
        };
        match ty {
            Type::Int => Value::Int(number),
            Type::U8 => Value::Int(number & 255),
            Type::Bool => Value::Bool(number & 1 == 1),
            Type::Float => Value::Float(number as f64),
            Type::Pointer(_) | Type::Ptr if matches!(kind, Kind::Zero) => Value::Null,
            _ => Value::Unset,
        }
    }

    pub(super) fn store(&mut self, (obj, offset): (usize, usize), ty: &Type, value: Value) -> Run<()> {
        if !self.is_inline(ty) {
            self.memory.objects[obj].1.insert(offset, value);
            return Ok(());
        }
        let Value::Address(from, start) = value else { return Err(Stop::Unknown) };
        // Everything is read before anything is written: they may overlap.
        let mut cells = Vec::new();
        self.collect((from, start), ty, 0, &mut cells)?;
        self.left = self.left.checked_sub(cells.len()).ok_or(Stop::Unknown)?;
        for (at, value) in cells {
            self.memory.objects[obj].1.insert(offset + at, value);
        }
        Ok(())
    }

    fn collect(&self, from: (usize, usize), ty: &Type, at: usize, cells: &mut Vec<(usize, Value)>) -> Run<()> {
        let layout = self.layout(ty)?;
        if layout.is_data_enum {
            let Value::Int(tag) = self.load(from, &Type::Int) else { return Err(Stop::Unknown) };
            cells.push((at, Value::Int(tag)));
            let payload = layout.enum_variants.iter().find(|(t, _)| *t == tag).and_then(|(_, ty)| ty.as_ref());
            return payload.map_or(Ok(()), |ty| self.collect_field((from.0, from.1 + 8), ty, at + 8, cells));
        }
        for (_, ty, offset) in &layout.fields {
            self.collect_field((from.0, from.1 + offset), ty, at + offset, cells)?;
        }
        Ok(())
    }

    fn collect_field(&self, from: (usize, usize), ty: &Type, at: usize, cells: &mut Vec<(usize, Value)>) -> Run<()> {
        if self.is_inline(ty) {
            return self.collect(from, ty, at, cells);
        }
        cells.push((at, self.load(from, ty)));
        Ok(())
    }

    /// A struct gets its own storage, anything else is already a copy.
    pub(super) fn copy(&mut self, value: Value, ty: &Type) -> Run<Value> {
        if !self.is_inline(ty) {
            return Ok(value);
        }
        let place = self.memory.allocate(Kind::Unset);
        self.store((place, 0), ty, value)?;
        Ok(Value::Address(place, 0))
    }
}
