//! Facts about types: what a value of a type owns and how it is dropped.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::sema::ir::StructLayout;
use crate::syntax::ast::Type;

pub(super) type TyId = u32;

/// The type `ptr`. Its pointers can lead to anything.
pub(super) const ANY: TyId = 0;

/// The type of pointers that are known only by the object they came with.
pub(super) const UNKNOWN: TyId = TyId::MAX;

/// Adds types to a sorted set.
pub(super) fn add_types(set: &mut Vec<TyId>, more: &[TyId]) {
    for ty in more {
        if let Err(at) = set.binary_search(ty) {
            set.insert(at, *ty);
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum DropKind {
    Ptr { zero_bytes: Option<usize> },
    Slice { elem_size: usize },
    Struct { key: String, size_bytes: usize },
    DataEnum { key: String },
}

/// Type queries with memoized answers. Types get small ids so that loans and
/// effect sets stay cheap to copy and compare.
pub(super) struct Types<'a> {
    pub layouts: &'a HashMap<String, StructLayout>,
    ids: RefCell<HashMap<Type, TyId>>,
    /// Types by id.
    names: RefCell<Vec<Type>>,
    /// Element types of raw buffers, by the buffer's type.
    elements: RefCell<HashMap<TyId, TyId>>,
    opaque: RefCell<HashSet<TyId>>,
    released: RefCell<HashMap<TyId, Rc<Vec<TyId>>>>,
    tracked: RefCell<HashMap<TyId, bool>>,
    links: RefCell<HashMap<TyId, bool>>,
    inline: RefCell<HashMap<TyId, Rc<Vec<TyId>>>>,
}

/// The layout key of a struct type.
pub(super) fn struct_key(ty: &Type) -> Option<String> {
    match ty {
        Type::Struct(Some(module), name) => Some(format!("{}::{}", module, name)),
        _ => None,
    }
}

impl<'a> Types<'a> {
    pub fn new(layouts: &'a HashMap<String, StructLayout>) -> Self {
        let types = Self {
            layouts,
            ids: RefCell::default(),
            names: RefCell::default(),
            elements: RefCell::default(),
            opaque: RefCell::default(),
            released: RefCell::default(),
            tracked: RefCell::default(),
            links: RefCell::default(),
            inline: RefCell::default(),
        };
        types.id(&Type::Ptr);
        types
    }

    pub fn id(&self, ty: &Type) -> TyId {
        if let Some(id) = self.ids.borrow().get(ty) {
            return *id;
        }
        let element = match ty {
            Type::Pointer(inner) => Some(self.id(inner)),
            _ => None,
        };
        let id = self.ids.borrow().len() as TyId;
        self.ids.borrow_mut().insert(ty.clone(), id);
        self.names.borrow_mut().push(ty.clone());
        if let Some(element) = element {
            self.elements.borrow_mut().insert(id, element);
        }
        if *ty == Type::Ptr || self.is_aggregate(ty) {
            self.opaque.borrow_mut().insert(id);
        }
        id
    }

    pub fn element(&self, buffer: TyId) -> Option<TyId> {
        self.elements.borrow().get(&buffer).copied()
    }

    /// A `ptr` or a by-value aggregate: its type does not name the pointers in it.
    pub fn hides_pointers(&self, ty: TyId) -> bool {
        self.opaque.borrow().contains(&ty)
    }

    /// The pointer types a value of this type can carry: the type itself, or
    /// those of its fields if it is a value struct or an enum.
    pub fn pointers_in(&self, ty: TyId) -> Rc<Vec<TyId>> {
        if ty == ANY || !self.hides_pointers(ty) {
            return Rc::new(vec![ty]);
        }
        if let Some(known) = self.inline.borrow().get(&ty) {
            return known.clone();
        }
        let mut out = Vec::new();
        let name = self.names.borrow()[ty as usize].clone();
        self.collect_pointers(&name, &mut Vec::new(), &mut out);
        let out = Rc::new(out);
        self.inline.borrow_mut().insert(ty, out.clone());
        out
    }

    fn collect_pointers(&self, ty: &Type, seen: &mut Vec<Type>, out: &mut Vec<TyId>) {
        if !self.tracks(ty) || seen.contains(ty) {
            return;
        }
        if !self.is_aggregate(ty) {
            return add_types(out, &[self.id(ty)]);
        }
        seen.push(ty.clone());
        let layout = struct_key(ty).and_then(|key| self.layouts.get(&key));
        for (_, field, _) in layout.iter().flat_map(|l| &l.fields) {
            self.collect_pointers(field, seen, out);
        }
        for payload in self.payloads(ty) {
            self.collect_pointers(payload, seen, out);
        }
    }

    /// The pointers in a field of this type with their offsets: a value struct
    /// lies inside the object, so its fields are fields of that object too.
    pub fn leaves(&self, ty: &Type) -> Vec<(usize, Type)> {
        let layout = struct_key(ty).and_then(|key| self.layouts.get(&key));
        let Some(layout) = layout.filter(|_| self.is_aggregate(ty) && !self.is_data_enum(ty)) else {
            return vec![(0, ty.clone())];
        };
        let fields = layout.fields.iter().filter(|(_, field, _)| self.tracks(field));
        fields.flat_map(|(_, field, at)| self.leaves(field).into_iter().map(move |(rel, t)| (at + rel, t))).collect()
    }

    /// True for functions of the modules that define `Vec` and `Map`.
    pub fn manages_cells(&self, func_key: &str) -> bool {
        let module = |key: &str| key.split("::").next().unwrap_or("").to_string();
        let home = module(func_key);
        self.layouts.iter().any(|(key, l)| {
            (l.live_elems.is_some() || l.map_drop.is_some()) && module(key) == home
        })
    }

    pub fn is_aggregate(&self, ty: &Type) -> bool {
        ty.is_value_aggregate(self.layouts)
    }

    pub fn is_data_enum(&self, ty: &Type) -> bool {
        ty.is_data_enum_with(self.layouts)
    }

    /// The struct a pointer refers to.
    pub fn pointee(&self, ty: &Type) -> Option<&'a StructLayout> {
        match ty {
            Type::Pointer(inner) => self.layouts.get(&struct_key(inner)?),
            _ => None,
        }
    }

    pub fn owns_field(&self, base_ty: &Type, offset: usize) -> bool {
        self.pointee(base_ty)
            .is_some_and(|l| l.owned_fields.iter().any(|(o, _)| *o == offset))
    }

    /// True if the field at `offset` is the element buffer of `Vec` or `Map`.
    /// Those elements belong to the container.
    pub fn is_cell_buffer(&self, base_ty: &Type, offset: usize) -> bool {
        self.pointee(base_ty).is_some_and(|l| {
            l.live_elems.as_ref().is_some_and(|(data, _, _)| *data == offset)
                || l.map_drop.as_ref().is_some_and(|m| m.0 == offset || m.1 == offset)
        })
    }

    pub fn drop_kind(&self, ty: &Type) -> Option<DropKind> {
        match ty {
            Type::Slice(inner) => Some(DropKind::Slice {
                elem_size: inner.size_bytes_with(self.layouts),
            }),
            Type::Str => Some(DropKind::Ptr { zero_bytes: None }),
            Type::Pointer(inner) => Some(match struct_key(inner) {
                Some(key) if self.layouts.contains_key(&key) => DropKind::Struct {
                    size_bytes: self.layouts[&key].size_bytes,
                    key,
                },
                _ => DropKind::Ptr { zero_bytes: None },
            }),
            Type::Enum(key, _) => self
                .payloads(ty)
                .any(|p| self.drop_kind(p).is_some())
                .then(|| DropKind::DataEnum { key: key.clone() }),
            _ => None,
        }
    }

    pub fn has_drop(&self, ty: &Type) -> bool {
        self.drop_kind(ty).is_some()
    }

    /// `str[]` owns its strings. Other slices only refer to their elements.
    pub fn owns_elements(&self, ty: &Type) -> bool {
        matches!(ty, Type::Slice(inner) if **inner == Type::Str)
    }

    /// The same question for the type of a loan.
    pub fn is_str_slice(&self, ty: TyId) -> bool {
        self.ids.borrow().get(&Type::Slice(Box::new(Type::Str))) == Some(&ty)
    }

    /// Element buffers of `Vec` and `Map`, whose loops remember their length.
    pub fn cell_buffers(&self, container: &Type) -> Vec<TyId> {
        let Some(layout) = self.pointee(container) else { return Vec::new() };
        let cells = layout.live_elems.iter().map(|(_, _, elem)| elem);
        let map = layout.map_drop.iter().flat_map(|m| [&m.4, &m.5]);
        let mut out: Vec<TyId> =
            cells.chain(map).map(|elem| self.id(&Type::Pointer(Box::new(elem.clone())))).collect();
        out.sort_unstable();
        out
    }

    /// Payload types of a data enum. Empty for everything else.
    pub fn payloads(&self, ty: &Type) -> impl Iterator<Item = &'a Type> {
        let layout = match ty {
            Type::Enum(key, _) => self.layouts.get(key).filter(|l| l.is_data_enum),
            _ => None,
        };
        layout.into_iter().flat_map(|l| &l.enum_variants).filter_map(|(_, p)| p.as_ref())
    }

    /// True if a value of this type can hold a pointer. Everything else is
    /// skipped by the analysis.
    pub fn tracks(&self, ty: &Type) -> bool {
        match ty {
            Type::Str | Type::Ptr | Type::Pointer(_) | Type::Slice(_) => true,
            Type::Struct(..) | Type::Enum(..) => {
                let id = self.id(ty);
                if let Some(known) = self.tracked.borrow().get(&id) {
                    return *known;
                }
                self.tracked.borrow_mut().insert(id, false);
                let found = match struct_key(ty).and_then(|k| self.layouts.get(&k)) {
                    Some(l) => l.fields.iter().any(|(_, f, _)| self.tracks(f)),
                    None => self.payloads(ty).any(|p| self.tracks(p)),
                };
                self.tracked.borrow_mut().insert(id, found);
                found
            }
            _ => false,
        }
    }

    /// Types of everything that dies with an owned value of type `ty`,
    /// the value itself included.
    pub fn released_with(&self, ty: &Type) -> Rc<Vec<TyId>> {
        let id = self.id(ty);
        if let Some(known) = self.released.borrow().get(&id) {
            return known.clone();
        }
        let mut out = Vec::new();
        self.collect_released(ty, &mut out);
        out.sort_unstable();
        let out = Rc::new(out);
        self.released.borrow_mut().insert(id, out.clone());
        out
    }

    /// True if an object of type `outer` can own memory of type `inner`.
    pub fn contains(&self, outer: TyId, inner: TyId) -> bool {
        if outer == inner {
            return self.is_link(outer);
        }
        let known = self.released.borrow().get(&outer).cloned();
        let parts = known.unwrap_or_else(|| {
            let ty = self.names.borrow()[outer as usize].clone();
            self.released_with(&ty)
        });
        parts.binary_search(&inner).is_ok()
    }

    /// True for nodes of linked structures: they can own nodes of their type.
    pub fn is_link(&self, ty: TyId) -> bool {
        if let Some(known) = self.links.borrow().get(&ty) {
            return *known;
        }
        let name = self.names.borrow()[ty as usize].clone();
        let found = self.owns_itself(&name, ty);
        self.links.borrow_mut().insert(ty, found);
        found
    }

    /// Node types whose plain pointers are trusted when `field` of an object of
    /// type `holder` releases something. The nodes of a list or a tree point at
    /// each other, and its owner may keep a pointer to the last one. Which node
    /// was released is not known, so the programmer keeps these pointers right.
    pub fn trusted_nodes(&self, holder: &Type, field: Option<usize>) -> Vec<TyId> {
        let layout = self.pointee(holder);
        let fields = layout.iter().flat_map(|l| &l.owned_fields);
        let led_by = fields.filter(|(at, _)| field.is_none_or(|f| f == *at)).map(|(_, ty)| ty);
        std::iter::once(holder).chain(led_by).map(|ty| self.id(ty)).filter(|id| self.is_link(*id)).collect()
    }

    fn owns_itself(&self, name: &Type, ty: TyId) -> bool {
        let Some(layout) = self.pointee(name) else { return false };
        let cells = layout.live_elems.iter().map(|(_, _, elem)| elem);
        let map = layout.map_drop.iter().flat_map(|m| [&m.4, &m.5]);
        let owned = layout.owned_fields.iter().map(|(_, field)| field);
        cells.chain(map).filter(|t| self.has_drop(t)).chain(owned).any(|part| {
            self.released_with(part).binary_search(&ty).is_ok()
        })
    }

    fn collect_released(&self, ty: &Type, out: &mut Vec<TyId>) {
        let id = self.id(ty);
        if out.contains(&id) {
            return;
        }
        out.push(id);
        for payload in self.payloads(ty) {
            if self.has_drop(payload) {
                self.collect_released(payload, out);
            }
        }
        if self.owns_elements(ty) {
            self.collect_released(&Type::Str, out);
        }
        let Some(layout) = self.pointee(ty) else { return };
        let cells = layout.live_elems.iter().map(|(_, _, elem)| elem);
        let map = layout.map_drop.iter().flat_map(|m| [&m.4, &m.5]);
        for elem in cells.chain(map).filter(|t| self.has_drop(t)) {
            self.collect_released(elem, out);
        }
        for (_, field) in &layout.owned_fields {
            self.collect_released(field, out);
        }
    }
}
