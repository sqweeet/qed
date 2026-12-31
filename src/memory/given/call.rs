//! Calls: the callee runs on the objects of its caller.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::Type;

use super::effects::Out;
use super::eval::COPY;
use super::fault::Fault;
use super::give::demote;
use super::heap::Heap;
use super::names::{Name, Renames};
use super::parts::pointers;
use super::quiet::Noise;
use super::spot::Spot;
use super::value::{Key, Ptr, Tag, Val};
use super::walk::Frame;
use super::{address, Active, Context, Pass};

/// What the names in a callee mean to its caller.
struct Back {
    /// The arguments, and what they do not lead to.
    args: BTreeMap<Key, (Key, BTreeSet<Key>)>,
    outside: Key,
    /// Objects of outer calls, each with the field that somebody knows of.
    others: BTreeSet<(Key, usize)>,
    /// Everything that was there before the call, and the names of that.
    before: Key,
    known: BTreeSet<Key>,
    /// What a `Name::Rest` stands for.
    rest: BTreeMap<Key, BTreeSet<Key>>,
}

impl Pass<'_> {
    /// None: the function does not return, as far as is known yet.
    pub(super) fn invoke(&mut self, func: usize, args: Vec<Val>, heap: Heap) -> Result<Option<Rc<Out>>, Fault> {
        self.reached.insert(func);
        // A recursive function ends where its argument is null, so that is
        // another call than one with an object.
        let context: Context = (func, args.iter().map(|val| val.ptrs().all(|ptr| ptr.tags.is_empty())).collect());
        if let Some(active) = self.active.get_mut(&context) {
            let (old, old_heap) = (active.args.clone(), active.heap.clone());
            active.args.iter_mut().zip(&args).for_each(|(mine, arg)| *mine = mine.join(arg));
            active.heap.join(&heap);
            active.changed |= active.args != old || active.heap != old_heap;
            let out = active.out.clone();
            self.consulted.insert(context);
            return Ok(out);
        }
        let key = (func, args, heap);
        if let Some(out) = self.cache.get(&key) {
            return Ok(out.clone());
        }
        let (_, args, heap) = key.clone();
        let before = std::mem::take(&mut self.consulted);
        let out = match self.recursive[func] {
            false => Frame::run(self, func, args, heap)?.map(Rc::new),
            true => self.settle(&context, args, heap)?,
        };
        self.consulted.remove(&context);
        if self.consulted.is_empty() {
            self.cache.insert(key, out.clone());
        }
        self.consulted.extend(before);
        Ok(out)
    }

    /// Runs a recursive function until neither its result nor what it gets from
    /// itself changes.
    fn settle(&mut self, context: &Context, args: Vec<Val>, heap: Heap) -> Result<Option<Rc<Out>>, Fault> {
        self.active.insert(context.clone(), Active { args, heap, out: None, changed: false });
        loop {
            let active = self.active.get_mut(context).expect("just added");
            active.changed = false;
            let (args, heap, old) = (active.args.clone(), active.heap.clone(), active.out.clone());
            let new = Frame::run(self, context.0, args, heap)?;
            let joined = match (&old, new) {
                (Some(old), Some(new)) => {
                    let mut out = Out::clone(old);
                    out.join(&new);
                    Some(Rc::new(out))
                }
                (None, new) => new.map(Rc::new),
                (old, None) => old.clone(),
            };
            let active = self.active.get_mut(context).expect("still there");
            if joined == old && !active.changed {
                self.active.remove(context);
                return Ok(joined);
            }
            active.out = joined;
        }
    }

    fn in_group(&self, key: Key, func: usize) -> bool {
        key != 0 && self.groups[func] == self.groups[self.names.func(key)]
    }
}

impl<'a> Frame<'a, '_> {
    pub(super) fn call(&mut self, expr: &'a TExpr) -> Result<Val, Fault> {
        let (targets, args) = match &expr.kind {
            TExprKind::Call { callee_key, args, .. } => {
                (self.pass.by_key.get(callee_key.as_str()).copied().into_iter().collect(), args)
            }
            TExprKind::CallIndirect { callee, args } => {
                self.expr(callee)?;
                (self.pass.targets(&callee.ty), args)
            }
            _ => return Ok(Val::default()),
        };
        let mut vals = Vec::new();
        for arg in args {
            let mut val = self.expr(arg)?;
            if val.ptrs().any(|ptr| ptr.key == 0 && !ptr.tags.is_empty()) {
                self.name(&mut val, address(arg));
            }
            self.state.pending.push(val);
        }
        vals.extend(self.state.pending.split_off(self.state.pending.len() - args.len()));
        for (val, arg) in vals.iter().zip(args) {
            let dead = val.ptrs().find_map(|ptr| ptr.dead.as_ref().filter(|dead| !dead.null));
            if let (Some(dead), true) = (dead, self.state.live) {
                return Err(self.fault(dead.clone(), arg));
            }
        }
        if targets.is_empty() {
            return self.call_foreign(expr, args, vals);
        }
        self.call_any(&targets, args, vals, expr)
    }

    /// One of these functions runs.
    fn call_any(&mut self, targets: &[usize], args: &'a [TExpr], vals: Vec<Val>, expr: &'a TExpr) -> Result<Val, Fault> {
        let before = self.state.clone();
        let mut result = Val::default();
        let mut after = super::frame::State::default();
        for &target in targets {
            self.state = before.clone();
            let val = match self.pass.quiet[target] == Noise::None && self.state.is_clean(&vals) {
                true => Val::default(),
                false => self.call_one(target, args, vals.clone(), expr)?,
            };
            if self.state.live {
                result = if after.live { result.join(&val) } else { val };
            }
            after.join(std::mem::take(&mut self.state));
        }
        self.state = after;
        Ok(result)
    }

    fn call_one(&mut self, callee: usize, args: &'a [TExpr], mut vals: Vec<Val>, expr: &'a TExpr) -> Result<Val, Fault> {
        // A method gets the address of a struct in a variable.
        let params = &self.pass.funcs[callee].params;
        let lent: Vec<usize> = (0..args.len().min(params.len()))
            .filter(|&i| self.is_inline(&args[i].ty) && !self.is_inline(&params[i].2) && self.pass.types.tracks(&args[i].ty))
            .collect();
        for &index in &lent {
            let copy = self.create(&args[index], COPY);
            self.state.pending.push(Val::of(copy.clone()));
            let val = std::mem::take(&mut vals[index]);
            self.put(Spot::Behind { base: copy, offset: 0, element: None }, &args[index].ty, val);
        }
        // What the first ones lead to is known only now.
        let copies = &self.state.pending[self.state.pending.len() - lent.len()..];
        lent.iter().zip(copies).for_each(|(index, copy)| vals[*index] = copy.clone());
        let result = self.run_callee(callee, vals, expr)?;
        let copies = self.state.pending.split_off(self.state.pending.len() - lent.len());
        if !self.state.live {
            return Ok(result);
        }
        self.state.pending.push(result);
        for (index, copy) in lent.into_iter().zip(copies) {
            let mut val = Val::default();
            for (at, ty) in pointers(self.pass.types, &args[index].ty) {
                val.add(at, &self.state.load(&copy.ptr(), at, self.pass.types.id(&ty), None));
            }
            if matches!(args[index].kind, TExprKind::LoadLocal(_) | TExprKind::FieldLoad { .. } | TExprKind::IndexLoad { .. }) {
                let spot = self.spot(&args[index])?;
                self.put(spot, &args[index].ty, val);
            }
        }
        Ok(self.state.pending.pop().expect("just pushed"))
    }

    fn run_callee(&mut self, callee: usize, vals: Vec<Val>, expr: &'a TExpr) -> Result<Val, Fault> {
        let place = address(expr);
        let results = pointers(self.pass.types, &expr.ty);
        let names: Vec<(usize, Key)> =
            results.iter().map(|(at, _)| (*at, self.pass.names.get(self.func, Name::Expr(place, *at)))).collect();
        names.iter().for_each(|(_, key)| self.state.forget(*key));

        // The names of the arguments in the callee.
        let mut given: BTreeMap<Key, Key> = BTreeMap::new();
        let mut back: BTreeMap<Key, (Key, BTreeSet<Key>)> = BTreeMap::new();
        for (index, val) in vals.iter().enumerate() {
            for (at, ptr) in val.0.iter().filter(|(_, ptr)| ptr.key != 0) {
                let param = self.pass.names.get(callee, Name::Param(index, *at));
                if let std::collections::btree_map::Entry::Vacant(entry) = given.entry(ptr.key) {
                    entry.insert(param);
                    back.insert(param, (ptr.key, ptr.above.clone()));
                }
            }
        }
        // Objects of other calls that run the same functions have one name.
        let pass = &mut *self.pass;
        let outside = pass.names.get(callee, Name::Outside);
        let mut others = self.state.heap.holders();
        others.extend(vals.iter().flat_map(Val::ptrs).flat_map(|ptr| ptr.places.iter().map(|place| (place.key, place.offset))));
        others.retain(|(key, _)| pass.in_group(*key, callee) && !given.contains_key(key));
        let outer: BTreeSet<Key> = others.iter().map(|(key, _)| *key).collect();
        let inward = |key: Key| given.get(&key).copied().unwrap_or(if outer.contains(&key) { outside } else { key });
        let all = |keys: &BTreeSet<Key>| {
            let known = keys.iter().filter(|key| given.contains_key(key) || !pass.in_group(**key, callee));
            let mut out: BTreeSet<Key> = known.map(|key| inward(*key)).collect();
            // This also holds if there are none, as in the first call.
            if pass.recursive[callee] && outer.is_subset(keys) {
                out.insert(outside);
            }
            out
        };
        let names_in = Renames { one: &inward, each: &|key, _| vec![inward(key)], all: &all };
        let is_calm = pass.quiet[callee] != Noise::Gives && !pass.recursive[callee];
        let mut heap = match is_calm {
            true => self.state.heap.take_part(&vals),
            false => std::mem::take(&mut self.state.heap),
        };
        heap.rename(&names_in);
        let mut vals = vals;
        vals.iter_mut().flat_map(Val::ptrs_mut).for_each(|ptr| ptr.rename(&names_in));
        let mut rest = BTreeMap::new();
        if is_calm {
            let params: BTreeSet<Key> = given.values().copied().collect();
            for (index, (at, ptr)) in vals.iter_mut().enumerate().flat_map(|(i, val)| val.0.iter_mut().map(move |part| (i, part))) {
                for (keys, is_apart) in [(&mut ptr.above, false), (&mut ptr.apart, true)] {
                    let (known, more): (BTreeSet<Key>, _) = std::mem::take(keys).into_iter().partition(|key| params.contains(key));
                    *keys = known;
                    let name = pass.names.get(callee, Name::Rest(index, *at, is_apart));
                    keys.insert(name);
                    rest.insert(name, more);
                }
            }
        }
        let before = pass.names.get(callee, Name::Before);
        let mut known: BTreeSet<Key> = self.known();
        known.extend([Name::Before, Name::Outside].map(|name| self.pass.names.get(self.func, name)));
        let back = Back { args: back, outside, others, before, known, rest };

        let out = self.pass.invoke(callee, vals, heap).map_err(|fault| self.blame(fault, expr))?;
        let Some(out) = out else {
            self.state.live = false;
            return Ok(Val::default());
        };
        let internal = self.pass.groups[callee] == self.pass.groups[self.func];
        Ok(self.come_back(&out, callee, internal, place, &names, &back))
    }

    fn come_back(
        &mut self,
        out: &Out,
        callee: usize,
        internal: bool,
        place: usize,
        names: &[(usize, Key)],
        back: &Back,
    ) -> Val {
        let mut result = out.result.clone();
        let mut heap = out.heap.clone();
        // Objects that the callee made get names of this call.
        let mut sites: BTreeMap<u32, u32> = BTreeMap::new();
        for site in &out.effects.made {
            let site_here = if internal { *site } else { self.pass.names.get(self.func, Name::Inside(place, *site)) };
            sites.insert(*site, site_here);
            demote(&mut self.state, site_here);
            self.effects.age(site_here);
            self.effects.made.insert(site_here);
            if !internal {
                heap.retag(&|tag| tag.older(site_here));
            }
        }
        let retag = |tag: Tag| sites.get(&tag.site()).map_or(tag, |site| tag.at_site(*site));
        if !internal {
            heap.retag(&retag);
            heap.groups = heap.groups.iter().map(|site| *sites.get(site).unwrap_or(site)).collect();
            heap.foreign = heap.foreign.iter().map(|site| *sites.get(site).unwrap_or(site)).collect();
            result.ptrs_mut().for_each(|ptr| ptr.retag(&retag));
        }

        let mut own: BTreeMap<Key, Key> = BTreeMap::new();
        for (at, ptr) in result.0.iter().filter(|(_, ptr)| ptr.key != 0 && !back.args.contains_key(&ptr.key)) {
            if let Some((_, name)) = names.iter().find(|(o, _)| o == at) {
                own.entry(ptr.key).or_insert(*name);
            }
        }
        let pass = &*self.pass;
        let outward = |key: Key| match (back.args.get(&key), own.get(&key)) {
            (Some((arg, _)), _) => *arg,
            (_, Some(name)) => *name,
            _ if pass.in_group(key, callee) => 0,
            _ => key,
        };
        // What an argument does not lead to, its parts do not lead to either.
        let widen = |keys: &BTreeSet<Key>| {
            let more = keys.iter().filter_map(|key| back.args.get(key)).flat_map(|(_, above)| above.iter().copied());
            let more = more.chain(back.others.iter().map(|(key, _)| *key).filter(|_| keys.contains(&back.outside)));
            let more = more.chain(back.known.iter().copied().filter(|_| keys.contains(&back.before)));
            let more = more.chain(keys.iter().filter_map(|key| back.rest.get(key)).flatten().copied());
            let named = keys.iter().filter(|key| !back.rest.contains_key(key));
            named.map(|key| outward(*key)).chain(more).filter(|key| *key != 0).collect::<BTreeSet<Key>>()
        };
        let each = |key: Key, offset: usize| match key == back.outside {
            true => back.others.iter().filter(|(_, at)| *at == offset).map(|(key, _)| *key).collect(),
            false => vec![outward(key)],
        };
        let names_out = Renames { one: &outward, each: &each, all: &widen };
        heap.rename(&names_out);
        result.ptrs_mut().for_each(|ptr| ptr.rename(&names_out));
        let effects = out.effects.renamed(&|key| outward(key), &widen, &retag);
        let gone: Vec<Key> = out.gone.iter().map(|key| outward(*key)).filter(|key| *key != 0).collect();
        let left: Vec<(Key, usize)> = out.left.iter().map(|(key, at)| (outward(*key), *at)).filter(|(key, _)| *key != 0).collect();

        self.state.leave(&|field| left.contains(&(field.key, field.offset)));
        self.state.heap.add_part(heap);
        self.state.left.extend(left);
        self.state.facts.change_all(&effects.changed);
        self.state.apply(&effects);
        if !effects.gives.is_empty() {
            self.state.steps.clear();
        }
        for (at, ptr) in result.0.iter_mut().filter(|(_, ptr)| ptr.key == 0 && !ptr.tags.is_empty()) {
            if let Some((_, name)) = names.iter().find(|(o, name)| o == at && !own.values().any(|used| used == name)) {
                ptr.key = *name;
            }
        }
        gone.into_iter().for_each(|key| self.end_object(key));

        // The same for the caller of this function.
        let (one, many) = (|key: Key| self.outer(key), |keys: &BTreeSet<Key>| self.outer_set(keys));
        let mut effects = effects.renamed(&one, &many, &|tag| tag);
        effects.made.clear();
        self.effects.join(&effects);
        result
    }

    /// Code of the library reads what it gets: the mistake is in the call.
    fn blame(&self, fault: Fault, expr: &TExpr) -> Fault {
        if self.pass.funcs[fault.func].is_library && !self.code.is_library {
            return Fault { func: self.func, span: expr.span, ..fault };
        }
        fault
    }

    /// C code. It may call the functions that it gets with the pointers that it
    /// gets, and return one of these.
    fn call_foreign(&mut self, expr: &'a TExpr, args: &'a [TExpr], vals: Vec<Val>) -> Result<Val, Fault> {
        let mut any = Ptr::default();
        vals.iter().flat_map(Val::ptrs).for_each(|ptr| any = any.join(ptr));
        self.state.pending.extend(vals.iter().cloned());
        for arg in args.iter().filter(|arg| matches!(arg.ty, Type::Fn { .. })) {
            let targets = match &arg.kind {
                TExprKind::FuncRef { target_sym } => self.pass.by_symbol.get(target_sym.as_str()).copied().into_iter().collect(),
                _ => self.pass.targets(&arg.ty),
            };
            for target in targets {
                let params = self.pass.funcs[target].params.iter();
                let vals = params.map(|(_, _, ty)| if self.pass.types.tracks(ty) { Val::of(any.clone()) } else { Val::default() });
                let vals: Vec<Val> = vals.collect();
                let skipped = self.state.clone();
                self.run_callee(target, vals, arg)?;
                self.state.join(skipped);
            }
        }
        self.state.pending.truncate(self.state.pending.len() - vals.len());
        let mut out = self.foreign(expr);
        if let Some((_, ptr)) = out.0.first_mut() {
            for (val, _) in vals.iter().zip(args).filter(|(_, arg)| arg.ty == expr.ty || expr.ty == Type::Ptr) {
                let key = ptr.key;
                val.ptrs().filter(|arg| !arg.is_null()).for_each(|arg| *ptr = ptr.join(arg));
                if ptr.key != key {
                    self.state.forget(key);
                    ptr.forget(key);
                    ptr.key = key;
                }
            }
        }
        Ok(out)
    }
}

impl Pass<'_> {
    fn targets(&self, ty: &Type) -> Vec<usize> {
        self.indirect.targets(ty).iter().filter_map(|key| self.by_key.get(key.as_str())).copied().collect()
    }
}
