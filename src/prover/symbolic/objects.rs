//! Struct objects: which pointers may be equal, and what their fields hold.
use crate::sema::collect::is_memory;
use crate::prover::effects::{Effects, StructId};
use crate::prover::hash::HashSet;
use crate::prover::linear::LinExpr;
use crate::prover::solver::Origin;
use crate::syntax::ast::Type;

use super::{FnVerifier, SymState, SymVal};

/// Where an object came from. Identities are numbered in creation order, so an
/// allocation differs from every object with a smaller number.
#[derive(Debug, Clone)]
pub(super) enum Identity {
    /// Allocated at the moment the identity was created.
    New,
    /// A parameter. A summary scenario analyses parameters of different blocks
    /// as different objects.
    Param,
    /// A pointer of unknown origin. If it was `held` by a local, it can also be
    /// an object that is not stored anywhere else.
    Unknown { held: bool },
    /// The pointer after a branch: one of these.
    OneOf(Vec<usize>),
    /// An inline struct field of another object.
    Inside(usize),
}

#[derive(Debug)]
pub(super) struct Object {
    pub ty: StructId,
    pub identity: Identity,
}

impl<'a> FnVerifier<'a> {
    pub(super) fn new_object(&mut self, ty: StructId, identity: Identity) -> usize {
        self.objects.push(Object { ty, identity });
        self.objects.len() - 1
    }

    /// A function, a constant slice, or the variables of a module.
    pub(super) fn symbol_address(&mut self, sym: &'a str, ty: &Type) -> SymVal {
        let len = self.world.statics.get(sym).copied();
        match (ty, len) {
            (Type::Slice(_), Some(len)) => SymVal::Slice(LinExpr::constant(len as i128)),
            (Type::Pointer(object), Some(_)) => {
                let Some(id) = self.world.struct_id(object) else { return SymVal::Opaque };
                let known = self.variables.get(sym).copied();
                // An argument may be a struct inside of a variable that can
                // hold memory. Nothing leads to the other variables.
                let identity = match is_memory(object) {
                    true => Identity::Unknown { held: false },
                    false => Identity::Param,
                };
                let obj = known.unwrap_or_else(|| self.new_object(id, identity));
                self.variables.insert(sym, obj);
                SymVal::Obj(obj)
            }
            (Type::Fn { .. }, _) => SymVal::NonNull,
            _ => SymVal::Opaque,
        }
    }

    /// The outermost object that contains this one.
    pub(super) fn root(&self, mut obj: usize) -> usize {
        while let Identity::Inside(parent) = self.objects[obj].identity {
            obj = parent;
        }
        obj
    }

    pub(super) fn targets(&self, obj: usize) -> Vec<usize> {
        match &self.objects[obj].identity {
            Identity::OneOf(targets) => targets.clone(),
            _ => vec![obj],
        }
    }

    /// The object was allocated by the function that is being verified.
    pub(super) fn is_allocated(&self, obj: usize) -> bool {
        self.targets(obj).iter().all(|&o| matches!(self.objects[self.root(o)].identity, Identity::New))
    }

    pub(super) fn may_alias(&self, state: &SymState, a: usize, b: usize) -> bool {
        if a == b {
            return true;
        }
        if !self.world.may_share(self.objects[a].ty, self.objects[b].ty) {
            return false;
        }
        let (old, new) = (self.root(a), self.root(b));
        if old == new {
            // Different fields of one object.
            return false;
        }
        let (old, new) = (old.min(new), old.max(new));
        match (&self.objects[old].identity, &self.objects[new].identity) {
            (Identity::OneOf(targets), _) => targets.iter().any(|&t| self.may_alias_root(state, t, new)),
            (_, Identity::OneOf(targets)) => targets.iter().any(|&t| self.may_alias_root(state, t, old)),
            _ => self.may_alias_root(state, old, new),
        }
    }

    fn may_alias_root(&self, state: &SymState, a: usize, b: usize) -> bool {
        let (a, b) = (self.root(a), self.root(b));
        let (old, new) = (a.min(b), a.max(b));
        match (&self.objects[old].identity, &self.objects[new].identity) {
            _ if old == new => true,
            (Identity::OneOf(targets), _) => targets.iter().any(|&t| self.may_alias_root(state, t, new)),
            (_, Identity::OneOf(targets)) => targets.iter().any(|&t| self.may_alias_root(state, t, old)),
            (_, Identity::New) | (Identity::Param, Identity::Param) => false,
            (Identity::New, Identity::Unknown { held: false }) => state.exposed.contains(&old),
            _ => true,
        }
    }

    /// One of two arguments may be, or contain, the other.
    pub(super) fn may_overlap(&self, state: &SymState, a: usize, b: usize) -> bool {
        self.may_alias(state, a, b)
            || (self.world.may_nest(self.objects[a].ty, self.objects[b].ty)
                && self.may_alias_root(state, a, b))
    }

    /// What an element or a field of an object that is not tracked holds. An
    /// inline struct is not copied by looking at it: it is a place in memory,
    /// and any pointer that left the local variables can lead to it.
    pub(super) fn place(&mut self, state: &mut SymState, base: &SymVal, name: &str, ty: &Type) -> SymVal {
        let Some(id) = self.world.struct_id(ty) else {
            return self.fresh(name.into(), ty, Origin::Lost);
        };
        // `p[0]` is the object `p` points to.
        self.expose(state, base);
        SymVal::Obj(self.new_object(id, Identity::Unknown { held: false }))
    }

    /// The address is copied to a place that is not tracked.
    pub(super) fn expose(&self, state: &mut SymState, val: &SymVal) {
        if let SymVal::Obj(obj) = val {
            for target in self.targets(*obj) {
                state.exposed.insert(self.root(target));
            }
        }
    }

    /// The inline struct at a field. Every path gives it the same identity.
    pub(super) fn inline_object(&mut self, obj: usize, offset: usize, ty: StructId) -> usize {
        if let Some(&known) = self.inline.get(&(obj, offset)) {
            return known;
        }
        let inner = match self.objects[obj].identity.clone() {
            Identity::OneOf(targets) => {
                let inner = targets.iter().map(|&t| self.inline_object(t, offset, ty)).collect();
                self.new_object(ty, Identity::OneOf(inner))
            }
            _ => self.new_object(ty, Identity::Inside(obj)),
        };
        self.inline.insert((obj, offset), inner);
        inner
    }

    pub(super) fn load_field(
        &mut self,
        state: &mut SymState,
        obj: usize,
        offset: usize,
        ty: &Type,
    ) -> SymVal {
        if let Some(inner) = self.world.struct_id(ty) {
            return SymVal::Obj(self.inline_object(obj, offset, inner));
        }
        if let Some(known) = state.fields.get(&(obj, offset)) {
            return known.clone();
        }
        let targets = self.targets(obj);
        let first = state.fields.get(&(targets[0], offset)).cloned();
        let val = match first {
            Some(v) if targets.iter().all(|&t| {
                state.fields.get(&(t, offset)).is_some_and(|other| other.same(&v))
            }) => v,
            _ => self.fresh_field(format!("__qed_lost_{offset}"), obj, offset, ty, Origin::Lost),
        };
        // Naming the value lets later reads agree with this one.
        if !matches!(val, SymVal::Opaque | SymVal::Bool(_)) {
            state.fields.insert((obj, offset), val.clone());
        }
        val
    }

    pub(super) fn store_field(
        &mut self,
        state: &mut SymState,
        obj: usize,
        offset: usize,
        ty: &Type,
        val: SymVal,
    ) {
        if self.world.struct_id(ty).is_some() {
            let SymVal::Obj(dst) = self.load_field(state, obj, offset, ty) else { return };
            return self.overwrite(state, dst, &val);
        }
        self.expose(state, &val);
        self.lose_field(state, obj, offset);
        if !matches!(val, SymVal::Opaque) {
            state.fields.insert((obj, offset), val);
        }
    }

    /// Forgets a field of the object and of everything that may be the object.
    pub(super) fn lose_field(&mut self, state: &mut SymState, obj: usize, offset: usize) {
        let hit: Vec<(usize, usize)> = state
            .fields
            .keys()
            .filter(|(o, off)| *off == offset && self.may_alias(state, *o, obj))
            .copied()
            .collect();
        hit.iter().for_each(|key| drop(state.fields.remove(key)));
        let known = |o: &usize| self.is_allocated(*o) || self.entry_objects.contains(&self.root(*o));
        if !self.targets(obj).iter().all(known) {
            state.deep = true;
        }
        if self.world.is_punned(self.objects[obj].ty) {
            let mut eff = Effects::default();
            self.world.punned_store(&mut eff);
            self.forget(state, &eff, None);
        }
    }

    /// Assigning an inline struct copies it into existing storage, which other
    /// pointers may refer to.
    pub(super) fn overwrite(&mut self, state: &mut SymState, dst: usize, val: &SymVal) {
        // The copy first: the source may overlap the destination.
        let src = self.copy_struct(state, val, self.objects[dst].ty);
        for (_, ty, offset) in self.world.structs[self.objects[dst].ty].fields.clone() {
            let val = self.load_field(state, src, offset, &ty);
            self.store_field(state, dst, offset, &ty, val);
        }
    }

    /// A copy has its own identity: a later write to either one does not
    /// change the other.
    pub(super) fn copy_struct(&mut self, state: &mut SymState, val: &SymVal, ty: StructId) -> usize {
        let dst = self.new_object(ty, Identity::New);
        if let SymVal::Obj(src) = val {
            self.copy_fields(state, dst, *src);
        }
        dst
    }

    fn copy_fields(&mut self, state: &mut SymState, dst: usize, src: usize) {
        for (_, ty, offset) in self.world.structs[self.objects[src].ty].fields.clone() {
            let val = self.load_field(state, src, offset, &ty);
            self.init_field(state, dst, offset, &ty, val);
        }
    }

    /// The first write to a field of an object nothing else refers to.
    pub(super) fn init_field(
        &mut self,
        state: &mut SymState,
        obj: usize,
        offset: usize,
        ty: &Type,
        val: SymVal,
    ) {
        match (val, self.world.struct_id(ty)) {
            (SymVal::Obj(src), Some(id)) => {
                let inner = self.inline_object(obj, offset, id);
                self.copy_fields(state, inner, src);
            }
            (SymVal::Opaque, _) | (_, Some(_)) => {}
            (val, None) => drop(state.fields.insert((obj, offset), val)),
        }
    }

    // ---- writes that are not followed one by one ----

    /// Drops every fact the effects may change. `reach` limits them to the
    /// objects a callee can get hold of.
    pub(super) fn forget(&self, state: &mut SymState, eff: &Effects, reach: Option<&Reach>) {
        if eff.text {
            state.text.clear();
        }
        if eff.fields.is_empty() {
            return;
        }
        state.deep = true;
        let hit: Vec<(usize, usize)> = state
            .fields
            .keys()
            .filter(|(obj, offset)| {
                let field = self.world.field_index(self.objects[*obj].ty, *offset);
                field.is_none_or(|i| eff.fields.contains(i))
                    && reach.is_none_or(|reach| self.in_reach(state, reach, *obj))
            })
            .copied()
            .collect();
        hit.iter().for_each(|key| drop(state.fields.remove(key)));
    }

    fn in_reach(&self, state: &SymState, reach: &Reach, obj: usize) -> bool {
        let ty = self.objects[obj].ty;
        reach.objects.iter().any(|&o| self.may_alias(state, o, obj))
            || ((reach.types.contains(&ty) || self.world.is_punned(ty))
                && self.targets(obj).iter().any(|&o| {
                    let root = self.root(o);
                    state.exposed.contains(&root) || !matches!(self.objects[root].identity, Identity::New)
                }))
    }

    /// Everything a callee can reach from its arguments.
    pub(super) fn reach(&self, state: &SymState, args: &[(SymVal, Type)]) -> Reach {
        let mut reach = Reach::default();
        let mut work: Vec<(SymVal, Type)> = args.to_vec();
        // Any function may use the variables of modules and what they lead to,
        // even if this one does not mention them.
        work.extend(self.variables.values().map(|&obj| (SymVal::Obj(obj), Type::Void)));
        for ty in &self.world.memory {
            reach.types.extend(self.world.reachable(ty));
        }
        while let Some((val, ty)) = work.pop() {
            let SymVal::Obj(obj) = val else {
                match self.world.struct_id(&ty) {
                    // Nothing is known about an inline struct that was never
                    // looked at, only its pointers matter.
                    Some(id) => work.extend(
                        self.world.structs[id].fields.iter().map(|f| (SymVal::Opaque, f.1.clone())),
                    ),
                    None if matches!(val, SymVal::Null) => {}
                    None => reach.types.extend(self.world.reachable(&ty)),
                }
                continue;
            };
            for obj in self.targets(obj).into_iter().chain([obj]) {
                if !reach.objects.insert(obj) {
                    continue;
                }
                for (_, ty, offset) in &self.world.structs[self.objects[obj].ty].fields {
                    let inner = self.inline.get(&(obj, *offset)).map(|&o| SymVal::Obj(o));
                    let known = inner.or_else(|| state.fields.get(&(obj, *offset)).cloned());
                    work.push((known.unwrap_or(SymVal::Opaque), ty.clone()));
                }
                // The callee may also find an alias with other known links.
                for &(other, _) in state.fields.keys() {
                    if !reach.objects.contains(&other) && self.may_alias(state, obj, other) {
                        work.push((SymVal::Obj(other), Type::Void));
                    }
                }
            }
        }
        reach
    }
}

#[derive(Debug, Default)]
pub(super) struct Reach {
    objects: HashSet<usize>,
    /// Structs behind pointers whose target is not known.
    types: HashSet<StructId>,
}
