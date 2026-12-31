//! What a call does to its arguments.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use crate::sema::border::foreign_values;
use crate::sema::ir::{CheckedProgram, TFunction};
use crate::syntax::ast::Type;

use super::release::{Clash, Later, Loss, Losses, Move, Release};
use super::spot::{Fresh, Inner, Spot};
use super::state::add_drop;
use super::types::TyId;
use super::value::{Held, Loan, Owns, Val};

/// Released memory: the field of the object that owned it, if known, and its
/// type.
pub(super) type Part = (Option<usize>, TyId);

/// Effects on one parameter.
#[derive(Debug, Clone, Default, PartialEq)]
pub(super) struct ParamEffect {
    /// The callee frees the argument or gives it to a new owner.
    pub consumes: bool,
    /// Owned contents that may be released.
    pub releases: BTreeSet<Part>,
    /// Objects that lost a field, in the argument or in something that came out
    /// of it.
    pub losses: Losses,
    /// The same for objects that plain pointers stored in it lead to.
    pub losses_via: Losses,
    /// Types of the values that came out of the argument and were freed.
    pub frees: BTreeSet<TyId>,
    /// `own` fields whose whole chain of nodes may be freed, with the plain
    /// fields that surely have a new value then.
    pub drops: BTreeMap<usize, BTreeSet<usize>>,
    /// The same for chains that may lose the rest behind some node.
    pub cuts: BTreeMap<usize, BTreeSet<usize>>,
    /// Plain fields that lead to objects which lost the whole chain of an `own`
    /// field, None if the field is not known. With them come the plain fields
    /// of these objects that surely have a new value then.
    pub drops_via: BTreeMap<Option<usize>, BTreeSet<usize>>,
    /// Plain fields that lead to a node which lost those behind it. With them
    /// come the plain fields of the argument that surely are right after that.
    pub cuts_via: BTreeMap<Option<usize>, BTreeSet<usize>>,
    /// A consumed argument may be freed with its whole chain of nodes.
    pub ends: bool,
    /// `own` fields that may lose some nodes of their chain to another owner.
    pub splits: BTreeSet<usize>,
    /// The same for objects reached through plain pointers stored in it. The
    /// field is the plain one.
    pub releases_via: BTreeSet<Part>,
    /// Element buffers of containers that were changed. Loops over them must
    /// not go on, even when nothing was released.
    pub changes: BTreeSet<Part>,
    /// The same for containers that plain pointers stored in it lead to. They
    /// may belong to any part of the argument's owner.
    pub changes_via: BTreeSet<TyId>,
    /// The pointer may be kept somewhere the analysis cannot follow.
    pub escapes: bool,
    /// Stored as an element of a plain slice or buffer. As with a direct
    /// `items[i] = x`, an owned argument moves there and nobody frees it.
    pub leaks: bool,
    /// A pointer of unknown origin may be in a plain field now, see `known.rs`.
    pub hides: bool,
    /// A borrow of the consumed object is stored in an object that its own plain
    /// pointers lead to. They must not lead to anything else.
    pub links: bool,
    /// Borrowed strings are stored through this `*str`. The strings of a
    /// `str[]` must not be replaced that way.
    pub fills: bool,
    /// Elements of the argument may be assigned, so it cannot be a constant.
    pub writes: bool,
    /// The fields that lead to them, None if one is not known. It tells which
    /// captures of a closure cannot be constants.
    pub writes_behind: BTreeSet<Option<usize>>,
    /// A raw pointer to the elements of the argument is taken, or C gets it.
    /// Nobody knows what is written there.
    pub raw: bool,
}

impl ParamEffect {
    /// What the caller's object lost if the argument is only a part of it.
    pub fn on_part(&self) -> ParamEffect {
        let mut losses = Losses::new();
        for (loss, fresh) in &self.losses {
            add_drop(&mut losses, Loss { outer: false, ..*loss }, fresh);
        }
        ParamEffect { losses, frees: self.frees.clone(), ..Default::default() }
    }
}

/// What the plain fields of the parameters hold when the function returns.
#[derive(Debug, Clone, Default, PartialEq)]
pub(super) struct Exit {
    /// `(into, entry)`: the object of parameter `into` keeps this borrow.
    pub kept: Vec<(usize, Held)>,
    /// Fields whose old value is gone on every path.
    pub replaced: BTreeSet<Fresh>,
}

#[derive(Debug, Clone, PartialEq)]
pub(super) struct Summary {
    pub params: Vec<ParamEffect>,
    /// The returned value. Its loans refer to parameters only.
    pub result: Val,
    /// None while no path is known to return.
    pub exit: Option<Exit>,
    /// Borrows stored in objects that plain pointers of parameters lead to.
    pub stores: Vec<(Loan, Held)>,
    /// Plain pointers read from parameters. The caller must not pass objects
    /// where these are dead.
    pub reads: BTreeSet<Loan>,
    /// Plain pointers read from parameters and given to an owner or freed.
    /// That is wrong if the caller knows who owns them.
    pub takes: BTreeSet<Loan>,
    /// Memory that must not be shared between arguments.
    pub clashes: BTreeSet<Clash>,
    /// The same inside one object that an argument leads to.
    pub later: BTreeSet<Later>,
    /// Parts of parameters that other parameters own now, with the borrows that
    /// they brought along.
    pub moves: BTreeSet<Move>,
    /// Chains of parameters that the returned value took nodes from, with the
    /// plain fields of the parameter that got a new value after that.
    pub gives: BTreeMap<Loan, BTreeSet<usize>>,
}

impl Summary {
    /// The starting point for recursive functions: no effects, no result.
    pub fn bottom(func: &TFunction) -> Self {
        let params = (0..func.params.len())
            .map(|i| ParamEffect {
                consumes: func.param_owned.get(i).copied().unwrap_or(false),
                ..Default::default()
            })
            .collect();
        Self {
            params,
            result: Val::none(),
            exit: None,
            stores: Vec::new(),
            reads: BTreeSet::new(),
            takes: BTreeSet::new(),
            clashes: BTreeSet::new(),
            later: BTreeSet::new(),
            moves: BTreeSet::new(),
            gives: BTreeMap::new(),
        }
    }

    pub fn merge(&mut self, other: &Summary) {
        if self.params.len() < other.params.len() {
            self.params.resize(other.params.len(), ParamEffect::default());
        }
        for (mine, theirs) in self.params.iter_mut().zip(&other.params) {
            mine.consumes |= theirs.consumes;
            mine.escapes |= theirs.escapes;
            mine.leaks |= theirs.leaks;
            mine.fills |= theirs.fills;
            mine.writes |= theirs.writes;
            mine.writes_behind.extend(&theirs.writes_behind);
            mine.raw |= theirs.raw;
            mine.hides |= theirs.hides;
            mine.links |= theirs.links;
            mine.releases.extend(&theirs.releases);
            theirs.losses.iter().for_each(|(loss, fresh)| add_drop(&mut mine.losses, *loss, fresh));
            theirs.losses_via.iter().for_each(|(loss, fresh)| add_drop(&mut mine.losses_via, *loss, fresh));
            mine.frees.extend(&theirs.frees);
            theirs.drops.iter().for_each(|(field, fresh)| add_drop(&mut mine.drops, *field, fresh));
            theirs.cuts.iter().for_each(|(field, fresh)| add_drop(&mut mine.cuts, *field, fresh));
            theirs.drops_via.iter().for_each(|(field, fresh)| add_drop(&mut mine.drops_via, *field, fresh));
            theirs.cuts_via.iter().for_each(|(field, fresh)| add_drop(&mut mine.cuts_via, *field, fresh));
            mine.splits.extend(&theirs.splits);
            mine.ends |= theirs.ends;
            mine.releases_via.extend(&theirs.releases_via);
            mine.changes.extend(&theirs.changes);
            mine.changes_via.extend(&theirs.changes_via);
        }
        self.result = join_results(&self.result, &other.result);
        if let Some(exit) = &other.exit {
            self.leave(exit);
        }
        for store in &other.stores {
            if !self.stores.contains(store) {
                self.stores.push(store.clone());
            }
        }
        self.reads.extend(&other.reads);
        self.takes.extend(&other.takes);
        self.clashes.extend(&other.clashes);
        self.later.extend(other.later.iter().cloned());
        self.moves.extend(&other.moves);
        other.gives.iter().for_each(|(from, fresh)| add_drop(&mut self.gives, *from, fresh));
    }

    /// May something that came out of parameter `index` be back there?
    pub fn puts_back(&self, index: usize) -> bool {
        self.moves.iter().any(|m| m.from == index && param_of(&m.into) == Some(index))
    }

    /// Did a loop give this field of every element behind `field` a new value?
    /// Then the elements were all there.
    pub fn has_cleared(&self, param: usize, field: Option<usize>, at: Spot) -> bool {
        let part = Some(Inner::Each(field, at.ty));
        self.exit.as_ref().is_some_and(|e| e.replaced.contains(&Fresh { param, part, offset: at.offset }))
    }

    /// The places where memory of parameter `param` may be released.
    pub fn releases_of(&self, param: usize) -> Vec<Release> {
        let Some(effect) = self.params.get(param) else { return Vec::new() };
        let mut out = Vec::new();
        for (via, parts) in [(false, &effect.releases), (true, &effect.releases_via)] {
            for (field, _) in parts {
                let release = Release { param, via, field: *field, chain: false };
                if out.last() != Some(&release) {
                    out.push(release);
                }
            }
        }
        out
    }

    /// Everything that may be released there, sorted.
    pub fn released_types(&self, release: &Release) -> Vec<TyId> {
        let effect = &self.params[release.param];
        let parts = if release.via { &effect.releases_via } else { &effect.releases };
        parts.iter().filter(|(field, _)| *field == release.field).map(|(_, ty)| *ty).collect()
    }

    /// Adds one more way to leave the function.
    pub fn leave(&mut self, exit: &Exit) {
        let Some(mine) = &mut self.exit else {
            self.exit = Some(exit.clone());
            return;
        };
        for (into, entry) in &exit.kept {
            let same = |(at, held): &(usize, Held)| {
                at == into
                    && (held.offset, held.ty, held.loan) == (entry.offset, entry.ty, entry.loan)
                    && (held.at, held.within, held.itself) == (entry.at, entry.within, entry.itself)
                    && held.dead.is_some() == entry.dead.is_some()
            };
            if !mine.kept.iter().any(same) {
                mine.kept.push((*into, entry.clone()));
            }
        }
        mine.replaced.retain(|field| exit.replaced.contains(field));
    }
}

/// The value of a call that returns `a` on some paths and `b` on others.
/// An owned pointer mixed with one of unknown origin cannot be freed.
pub(super) fn join_results(a: &Val, b: &Val) -> Val {
    let mut out = a.join(b);
    if out.owns == Owns::Maybe {
        out.owns = Owns::No;
        out.raw = true;
    }
    out
}

/// Does the loan in a summary refer to parameter `index`?
pub(super) fn param_of(loan: &Loan) -> Option<usize> {
    match loan.root {
        super::value::Root::Param(index) => Some(index),
        _ => None,
    }
}

/// Summaries for calls through a function value. Every function whose address
/// is taken is known, so the join over one signature covers all targets.
#[derive(Default)]
pub(super) struct IndirectCalls {
    targets: HashMap<Type, Vec<String>>,
    /// A value of these types may be a C function.
    foreign: HashSet<Type>,
}

impl IndirectCalls {
    pub fn new(program: &CheckedProgram, taken: &HashSet<String>) -> Self {
        let mut targets: HashMap<Type, Vec<String>> = HashMap::new();
        for func in program.functions.iter().filter(|f| taken.contains(&f.key)) {
            let ty = Type::Fn {
                params: func.params.iter().map(|(_, _, t)| t.clone()).collect(),
                ret: Box::new(func.return_type.clone()),
            };
            targets.entry(ty).or_default().push(func.key.clone());
        }
        Self { targets, foreign: foreign_values(program) }
    }

    /// Functions that return a borrowed string while another function of the
    /// same signature returns a new one.
    pub fn str_disagreements(&self, summaries: &HashMap<String, Summary>) -> HashSet<String> {
        let mut out = HashSet::new();
        for (ty, keys) in &self.targets {
            if !matches!(ty, Type::Fn { ret, .. } if **ret == Type::Str) {
                continue;
            }
            let owned = |key: &&String| summaries.get(*key).is_some_and(|s| s.result.owns == Owns::Yes);
            if keys.iter().any(|k| owned(&k)) {
                out.extend(keys.iter().filter(|k| !owned(k)).cloned());
            }
        }
        out
    }

    pub fn may_be_foreign(&self, ty: &Type) -> bool {
        self.foreign.contains(ty)
    }

    pub fn targets(&self, ty: &Type) -> &[String] {
        self.targets.get(ty).map(Vec::as_slice).unwrap_or_default()
    }
}
