//! What a piece of code may write, found from its text alone. The symbolic
//! executor uses it wherever it cannot follow the writes one by one: loops,
//! calls without a matching summary, unknown functions.
use std::collections::HashMap as Table;

use crate::sema::ir::{StructLayout, TExpr, TExprKind, TFuncRef, TFunction, TStmt};
use crate::syntax::ast::Type;

use super::enums::Enums;
use super::hash::{HashMap, HashSet};
use super::walk::{each_expr, each_stmt, own_exprs};

pub(super) type StructId = usize;

/// A set of struct fields, numbered across the program.
#[derive(Debug, Clone, Default, PartialEq)]
pub(super) struct FieldSet(Vec<u64>);

impl FieldSet {
    fn insert(&mut self, i: usize) {
        if self.0.len() <= i / 64 {
            self.0.resize(i / 64 + 1, 0);
        }
        self.0[i / 64] |= 1 << (i % 64);
    }

    pub(super) fn contains(&self, i: usize) -> bool {
        self.0.get(i / 64).is_some_and(|word| word >> (i % 64) & 1 == 1)
    }

    pub(super) fn is_empty(&self) -> bool {
        self.0.iter().all(|&word| word == 0)
    }

    fn extend(&mut self, other: &Self) {
        if self.0.len() < other.0.len() {
            self.0.resize(other.0.len(), 0);
        }
        self.0.iter_mut().zip(&other.0).for_each(|(a, b)| *a |= b);
    }
}

#[derive(Debug, Clone, Default, PartialEq)]
pub(super) struct Effects {
    pub fields: FieldSet,
    /// The bytes of a string may change, and with them its length.
    pub text: bool,
    /// C code may call back, and it can keep any pointer it was ever given.
    pub foreign: bool,
}

impl Effects {
    pub(super) fn is_empty(&self) -> bool {
        !self.text && self.fields.is_empty()
    }

    fn extend(&mut self, other: &Self) {
        self.fields.extend(&other.fields);
        self.text |= other.text;
        self.foreign |= other.foreign;
    }
}

pub(super) struct StructInfo {
    /// `(name, type, offset)`
    pub fields: Vec<(String, Type, usize)>,
    /// Number of the first field in a `FieldSet`.
    first: usize,
    /// Some pointer to it is also used as a pointer to something else.
    punned: bool,
}

/// The program as seen by the executor.
pub(super) struct World<'a> {
    pub registry: &'a Table<String, TFuncRef>,
    pub layouts: &'a Table<String, StructLayout>,
    pub structs: Vec<StructInfo>,
    pub enums: Enums<'a>,
    ids: Table<String, StructId>,
    /// Element types whose pointers are also used with another type.
    punned_elems: HashSet<Type>,
    effects: HashMap<String, Effects>,
    /// Every field and string, for a function without a known body.
    anything: Effects,
    /// Union over all functions whose address is taken.
    indirect: Effects,
}

pub(super) fn is_struct_ptr(ty: &Type) -> bool {
    matches!(ty, Type::Pointer(inner) if matches!(**inner, Type::Struct(_, _)))
}

fn reaches_fn(ty: &Type) -> bool {
    match ty {
        Type::Fn { .. } => true,
        Type::Pointer(inner) | Type::Slice(inner) => reaches_fn(inner),
        _ => false,
    }
}

impl<'a> World<'a> {
    pub(super) fn new(
        registry: &'a Table<String, TFuncRef>,
        layouts: &'a Table<String, StructLayout>,
        enum_tags: &'a Table<String, Vec<i64>>,
        functions: &[TFunction],
        tests: &[TFunction],
    ) -> Self {
        let mut keys: Vec<&String> = layouts.keys().collect();
        keys.sort_unstable();
        let mut first = 0;
        let structs = keys
            .iter()
            .map(|&key| {
                let fields = layouts[key].fields.clone();
                first += fields.len();
                let first = first - fields.len();
                StructInfo { fields, first, punned: false }
            })
            .collect();
        let mut world = Self {
            registry,
            layouts,
            structs,
            enums: Enums::new(layouts, enum_tags),
            ids: keys.into_iter().cloned().zip(0..).collect(),
            punned_elems: HashSet::default(),
            effects: HashMap::default(),
            anything: Effects { fields: FieldSet(vec![u64::MAX; first / 64 + 1]), text: true, foreign: true },
            indirect: Effects::default(),
        };
        world.find_puns(functions, tests);
        for info in world.structs.iter().filter(|info| info.punned) {
            info.fields.iter().for_each(|(_, ty, _)| world.enums.open_storage(ty));
        }
        world.punned_elems.iter().for_each(|ty| world.enums.open_storage(ty));
        world.find_effects(functions, tests);
        world
    }

    pub(super) fn struct_id(&self, ty: &Type) -> Option<StructId> {
        match ty {
            Type::Struct(Some(m), name) => self.ids.get(&format!("{m}::{name}")).copied(),
            _ => None,
        }
    }

    pub(super) fn field_index(&self, id: StructId, offset: usize) -> Option<usize> {
        let info = &self.structs[id];
        info.fields.iter().position(|f| f.2 == offset).map(|i| info.first + i)
    }

    pub(super) fn field_type(&self, id: StructId, offset: usize) -> Option<&Type> {
        self.structs[id].fields.iter().find(|f| f.2 == offset).map(|f| &f.1)
    }

    /// Structs a value of this type leads to.
    pub(super) fn reachable(&self, ty: &Type) -> HashSet<StructId> {
        let mut direct = Vec::new();
        self.targets(ty, &mut direct);
        self.closure(direct)
    }

    /// Two pointers of these types may hold the same address.
    pub(super) fn may_share(&self, a: StructId, b: StructId) -> bool {
        a == b || (self.structs[a].punned && self.structs[b].punned)
    }

    /// One of the structs contains the other as an inline field.
    pub(super) fn may_nest(&self, a: StructId, b: StructId) -> bool {
        let inline = |outer: StructId, inner| {
            let mut work = vec![outer];
            while let Some(id) = work.pop() {
                for (_, ty, _) in &self.structs[id].fields {
                    match self.struct_id(ty) {
                        Some(found) if found == inner => return true,
                        found => work.extend(found),
                    }
                }
            }
            false
        };
        inline(a, b) || inline(b, a)
    }

    pub(super) fn is_punned(&self, id: StructId) -> bool {
        self.structs[id].punned
    }

    fn targets(&self, ty: &Type, out: &mut Vec<StructId>) {
        match ty {
            Type::Struct(_, _) => out.extend(self.struct_id(ty)),
            Type::Pointer(inner) | Type::Slice(inner) => self.targets(inner, out),
            Type::Enum(key, _) => {
                for (_, payload) in self.layouts.get(key).iter().flat_map(|l| &l.enum_variants) {
                    payload.iter().for_each(|ty| self.targets(ty, out));
                }
            }
            _ => {}
        }
    }

    fn closure(&self, mut work: Vec<StructId>) -> HashSet<StructId> {
        let mut seen = HashSet::default();
        while let Some(id) = work.pop() {
            if seen.insert(id) {
                self.structs[id].fields.iter().for_each(|(_, ty, _)| self.targets(ty, &mut work));
            }
        }
        seen
    }

    // ---- pointers seen under two types ----

    fn pun(&mut self, from: &Type, to: &Type) {
        let bytes = |ty: &Type| matches!(ty, Type::Pointer(e) if **e == Type::U8);
        let text_view = (*from == Type::Str && bytes(to)) || (bytes(from) && *to == Type::Str);
        let pointer = |ty: &Type| matches!(ty, Type::Ptr | Type::Pointer(_) | Type::Str);
        if from == to || text_view || !pointer(from) || !pointer(to) {
            return;
        }
        for ty in [from, to] {
            if let Type::Pointer(elem) = ty {
                match self.struct_id(elem) {
                    Some(id) => self.structs[id].punned = true,
                    None => drop(self.punned_elems.insert((**elem).clone())),
                }
            }
        }
    }

    /// Finds explicit casts and the places where `*T` silently becomes `ptr`.
    fn find_puns(&mut self, functions: &[TFunction], tests: &[TFunction]) {
        let mut pairs: Vec<(Type, Type)> = Vec::new();
        for func in functions.iter().chain(tests) {
            each_stmt(&func.body, &mut |stmt| {
                match stmt {
                    TStmt::StoreLocal { slot, value, .. } => {
                        pairs.push((value.ty.clone(), func.slot_types[*slot].clone()));
                    }
                    TStmt::StoreIndex { elem_ty: ty, value, .. }
                    | TStmt::StoreField { field_ty: ty, value, .. } => {
                        pairs.push((value.ty.clone(), ty.clone()));
                    }
                    TStmt::Return { value: Some(value), .. } => {
                        pairs.push((value.ty.clone(), func.return_type.clone()));
                    }
                    _ => {}
                }
                own_exprs(stmt, &mut |e| each_expr(e, &mut |e| match &e.kind {
                    TExprKind::Cast { from_ty, to_ty, .. } => {
                        pairs.push((from_ty.clone(), to_ty.clone()));
                    }
                    TExprKind::Call { callee_key, args, .. } => {
                        if let Some(callee) = self.registry.get(callee_key) {
                            let types = args.iter().map(|a| a.ty.clone());
                            pairs.extend(types.zip(callee.param_types.iter().cloned()));
                        }
                    }
                    TExprKind::CallIndirect { callee, args } => {
                        if let Type::Fn { params, .. } = &callee.ty {
                            pairs.extend(args.iter().map(|a| a.ty.clone()).zip(params.iter().cloned()));
                        }
                    }
                    TExprKind::NewStruct { field_inits, .. } => {
                        pairs.extend(field_inits.iter().map(|(_, ty, e)| (e.ty.clone(), ty.clone())));
                    }
                    _ => {}
                }));
            });
        }
        pairs.iter().for_each(|(from, to)| self.pun(from, to));
    }

    // ---- effects ----

    fn all_fields(&self, id: StructId, out: &mut FieldSet) {
        for (i, (_, ty, _)) in self.structs[id].fields.iter().enumerate() {
            match self.struct_id(ty) {
                Some(inner) => self.all_fields(inner, out),
                None => out.insert(self.structs[id].first + i),
            }
        }
    }

    /// A write through a pointer that is also used with another type.
    pub(super) fn punned_store(&self, eff: &mut Effects) {
        eff.text = true;
        for id in (0..self.structs.len()).filter(|&id| self.structs[id].punned) {
            self.all_fields(id, &mut eff.fields);
        }
    }

    pub(super) fn store_elem(&self, elem: &Type, eff: &mut Effects) {
        eff.text |= *elem == Type::U8;
        let id = self.struct_id(elem);
        if let Some(id) = id {
            self.all_fields(id, &mut eff.fields);
        }
        if id.is_some_and(|id| self.structs[id].punned) || self.punned_elems.contains(elem) {
            self.punned_store(eff);
        }
    }

    pub(super) fn store_field(&self, base: &Type, offset: usize, ty: &Type, eff: &mut Effects) {
        let owner = if let Type::Pointer(inner) = base { inner } else { base };
        let Some(id) = self.struct_id(owner) else { return };
        match self.struct_id(ty) {
            Some(inner) => self.all_fields(inner, &mut eff.fields),
            None => self.field_index(id, offset).into_iter().for_each(|i| eff.fields.insert(i)),
        }
        if self.structs[id].punned {
            self.punned_store(eff);
        }
    }

    pub(super) fn call_effects(&self, callee_key: &str) -> &Effects {
        self.effects.get(callee_key).unwrap_or(&self.anything)
    }

    pub(super) fn indirect_effects(&self) -> &Effects {
        &self.indirect
    }

    pub(super) fn expr_effects(&self, expr: &TExpr, eff: &mut Effects) {
        each_expr(expr, &mut |e| match &e.kind {
            TExprKind::Call { callee_key, .. } => eff.extend(self.call_effects(callee_key)),
            TExprKind::CallIndirect { .. } => eff.extend(&self.indirect),
            _ => {}
        });
    }

    /// What a statement writes itself, without the statements inside of it.
    pub(super) fn stmt_effects(&self, stmt: &TStmt, eff: &mut Effects) {
        match stmt {
            TStmt::StoreIndex { elem_ty, .. } => self.store_elem(elem_ty, eff),
            TStmt::StoreField { base, offset, field_ty, .. } => {
                self.store_field(&base.ty, *offset, field_ty, eff);
            }
            _ => {}
        }
        own_exprs(stmt, &mut |e| self.expr_effects(e, eff));
    }

    /// An extern function may write whatever its pointers lead to. One that
    /// takes no pointer is assumed to leave the memory of the program alone.
    fn extern_effects(&self, callee: &TFuncRef) -> Effects {
        let mut eff = Effects::default();
        for ty in &callee.param_types {
            for id in self.reachable(ty) {
                self.all_fields(id, &mut eff.fields);
            }
            if matches!(ty, Type::Ptr | Type::Pointer(_) | Type::Slice(_)) {
                self.punned_store(&mut eff);
            }
        }
        eff
    }

    fn find_effects(&mut self, functions: &[TFunction], tests: &[TFunction]) {
        // A callback handed to C once may run during any later C call.
        let externs = || self.registry.values().filter(|f| f.is_extern);
        let callbacks = externs().any(|f| {
            f.param_types.iter().chain([&f.return_type]).any(|ty| {
                let inside = |id: StructId| self.structs[id].fields.iter().any(|f| reaches_fn(&f.1));
                reaches_fn(ty) || self.reachable(ty).into_iter().any(inside)
            })
        });
        let foreign: Vec<(String, Effects)> = self
            .registry
            .iter()
            .filter(|(_, f)| f.is_extern)
            .map(|(key, f)| (key.clone(), self.extern_effects(f)))
            .collect();

        self.effects = foreign.iter().cloned().collect();
        for func in functions {
            self.effects.insert(func.key.clone(), Effects::default());
        }
        let mut taken: HashSet<&str> = HashSet::default();
        let mut own: Vec<(&str, Effects, Vec<&str>, bool)> = Vec::new();
        for func in functions.iter().chain(tests) {
            // Calls of functions with a body add nothing yet.
            let mut eff = Effects::default();
            each_stmt(&func.body, &mut |stmt| self.stmt_effects(stmt, &mut eff));
            let (mut calls, mut indirect) = (Vec::new(), false);
            each_stmt(&func.body, &mut |stmt| {
                own_exprs(stmt, &mut |e| each_expr(e, &mut |e| match &e.kind {
                    TExprKind::FuncRef { target_sym } => drop(taken.insert(target_sym)),
                    TExprKind::Call { callee_key, .. } => calls.push(callee_key.as_str()),
                    TExprKind::CallIndirect { .. } => indirect = true,
                    _ => {}
                }));
            });
            calls.sort_unstable();
            calls.dedup();
            own.push((&func.key, eff, calls, indirect));
        }
        let taken: Vec<&str> = functions
            .iter()
            .filter(|f| taken.contains(f.sym_name.as_str()))
            .map(|f| f.key.as_str())
            .collect();

        // Effects only grow, and there are finitely many of them.
        loop {
            let mut changed = false;
            for (key, local, calls, indirect) in &own {
                let mut eff = local.clone();
                calls.iter().for_each(|&callee| eff.extend(self.call_effects(callee)));
                if *indirect {
                    eff.extend(&self.indirect);
                }
                changed |= self.effects.get(*key) != Some(&eff);
                self.effects.insert(key.to_string(), eff);
            }
            let mut indirect = self.indirect.clone();
            taken.iter().for_each(|&key| indirect.extend(self.call_effects(key)));
            if callbacks {
                foreign.iter().for_each(|(_, eff)| indirect.extend(eff));
                for (key, eff) in &foreign {
                    let mut eff = eff.clone();
                    eff.extend(&indirect);
                    eff.foreign = true;
                    self.effects.insert(key.clone(), eff);
                }
            }
            changed |= indirect != self.indirect;
            self.indirect = indirect;
            if !changed {
                return;
            }
        }
    }
}
