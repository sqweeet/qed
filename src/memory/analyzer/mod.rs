//! Ownership analysis and lowering of one function.
//!
//! The analyzer walks the checked body, tracks what every pointer-like slot
//! owns or borrows, and writes the body again with explicit moves and drops.
//! The input is never changed, so a function can be analyzed again when later
//! code shows that a slot needs a hidden owner or a parameter is consumed.

mod address;
mod behind;
mod below;
mod borrow;
mod call;
mod chains;
mod clash;
mod constant;
mod create;
mod diag;
mod diag_free;
mod effects;
mod elements;
mod expr;
mod fields;
mod follow;
mod free;
mod front;
mod hold;
mod inline;
mod known;
mod loops;
mod losses;
mod mapping;
mod order;
mod owned;
mod ownerless;
mod parts;
mod pieces;
mod place;
mod ret;
mod scope;
mod spots;
mod stmt;
mod store;
mod take;
mod unchecked;
mod within;

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::{TExpr, RawArrays, TFuncRef, TFunction, TStmt};
use crate::syntax::ast::Type;

use super::build::{null, store, Slots};
use super::drops::DropGlue;
use super::callgraph::Bodies;
use super::literals::Literals;
use super::state::State;
use super::UncheckedFree;
use super::release::Release;
use super::summary::{IndirectCalls, Part, Summary};
use super::types::Types;
use super::value::{may_match, Cause, Dead, Loan, Reach, Root, Val};
use super::walk::{direct_field, each_expr, each_stmt_in};
use super::writes::Writes;

/// Facts shared by all functions of the program.
pub(super) struct Context<'a> {
    pub types: &'a Types<'a>,
    pub registry: &'a HashMap<String, TFuncRef>,
    pub indirect: &'a IndirectCalls,
    pub arrays: &'a RawArrays,
    pub glue: RefCell<DropGlue>,
    pub zeroize: bool,
    pub literals: RefCell<Literals>,
    pub bodies: &'a Bodies,
    pub writes: &'a Writes,
}

/// Decisions that change how a whole function is analyzed. Each one is found
/// while walking the body and makes the analysis start again.
#[derive(Debug, Clone, Default, PartialEq)]
pub(super) struct Plan {
    /// Slots that own their value on some paths only. A second slot holds the
    /// pointer to free, or null.
    pub partly_owned: Vec<usize>,
    /// Parameters the body frees or stores for good.
    pub consumed: Vec<bool>,
    /// The function builds a string on some path, so it copies the others.
    pub returns_owned_str: bool,
    /// Strings read from a `str[]` whose place is overwritten while they are in
    /// use, as in a swap. These variables get a copy.
    pub copied: BTreeSet<usize>,
    /// Places where a local that owns its value is stored in a plain field and
    /// used later. The field borrows there, otherwise it takes the value.
    pub lent: Vec<Span>,
    /// `v[..]` in an arena copies elements that own heap memory, so the copy
    /// has an owner that frees them. It is a part of the arena only if the
    /// function breaks the rules for an owner, for example by storing other
    /// values of the arena in the copy.
    pub copies_in_arena: bool,
}

pub(super) struct Outcome {
    pub body: Vec<TStmt>,
    pub slots: Slots,
    pub summary: Summary,
    pub unchecked: BTreeSet<UncheckedFree>,
}

/// The value of an expression after its setup code has run.
#[derive(Debug, Clone)]
struct Res {
    expr: TExpr,
    val: Val,
}

/// An operand that waits for the others of its statement.
#[derive(Debug, Clone)]
struct Operand {
    val: Rc<Val>,
    /// The variable it was read from. No expression assigns to a variable, so
    /// that one still holds the same pointer.
    slot: Option<usize>,
}

impl Operand {
    fn new(val: impl Into<Rc<Val>>, slot: Option<usize>) -> Self {
        Self { val: val.into(), slot }
    }
}

struct Analyzer<'a> {
    ctx: &'a Context<'a>,
    func: &'a TFunction,
    summaries: &'a HashMap<String, Summary>,
    plan: Plan,
    /// The plan for the next attempt.
    wanted: Plan,
    slots: Slots,
    /// Variables with one value only, read from a field of another variable:
    /// `let l = env.l`.
    field_names: HashMap<usize, (usize, usize)>,
    hidden: HashMap<usize, usize>,
    state: State,
    scopes: Vec<scope::Scope<'a>>,
    /// Scope index that declares a slot, while the slot is in scope.
    declared: HashMap<usize, usize>,
    arenas: HashSet<usize>,
    loops: Vec<loops::LoopExits>,
    /// Loop states found earlier, keyed by statement address. Inner loops
    /// start from them when an outer loop is analyzed again.
    loop_heads: HashMap<usize, State>,
    /// What the last loop over a container did to all of its elements.
    cleared: Vec<elements::Cleared>,
    /// Operands that are evaluated but not used yet.
    pending: Vec<Operand>,
    /// `x.f = g(x.f)`: the field is replaced anyway, so passing it moves it.
    replaced_field: Option<(usize, usize)>,
    summary: Summary,
    unchecked: BTreeSet<UncheckedFree>,
    /// Releases of memory that belongs to parameters. `Loan::doubt` counts
    /// from one.
    doubts: Vec<Release>,
    /// Who made the releases of these numbers.
    releasers: BTreeMap<u16, clash::Releasers>,
    returns: Vec<ret::Returned>,
    /// Where locals were moved into plain fields.
    plain_moves: Vec<Span>,
    /// The store that is checked right now, see `follow.rs`.
    storing: Option<follow::Early>,
    early_spans: HashMap<follow::Early, Span>,
    /// An early store whose object did not get the expected owner.
    unowned: Option<CompileError>,
    /// The statement being analyzed. What a scope frees at its end is reported there.
    now: Span,
    /// A part of a copied struct was replaced through a pointer to the copy.
    broken_copy: Option<CompileError>,
    /// Such a copy got an owner in this attempt.
    owned_copies: bool,
    last_id: u32,
    /// The function belongs to `Vec` or `Map` and moves their elements by hand.
    manages_cells: bool,
}

pub(super) fn analyze_function(
    ctx: &Context,
    func: &TFunction,
    summaries: &HashMap<String, Summary>,
    plan: &mut Plan,
) -> Result<Outcome, (CompileError, Summary)> {
    let start = plan.clone();
    loop {
        let mut analyzer = Analyzer::new(ctx, func, summaries, plan.clone());
        let result = analyzer.run();
        // Errors found on the way to a new plan may be caused by the old one.
        if analyzer.wanted.consumed != plan.consumed
            || analyzer.wanted.returns_owned_str != plan.returns_owned_str
            || analyzer.wanted.copied != plan.copied
            || analyzer.wanted.lent != plan.lent
            || (result.is_ok() && analyzer.wanted != *plan)
        {
            *plan = analyzer.wanted;
            continue;
        }
        if analyzer.owned_copies && result.is_err() {
            *plan = Plan { copies_in_arena: true, ..start.clone() };
            continue;
        }
        return match result {
            Ok(body) => {
                Ok(Outcome { body, slots: analyzer.slots, summary: analyzer.summary, unchecked: analyzer.unchecked })
            }
            Err(error) => Err((error, analyzer.summary)),
        };
    }
}

impl<'a> Analyzer<'a> {
    fn new(
        ctx: &'a Context<'a>,
        func: &'a TFunction,
        summaries: &'a HashMap<String, Summary>,
        mut plan: Plan,
    ) -> Self {
        plan.consumed.resize(func.params.len(), false);
        let slots = Slots { names: func.slot_names.clone(), types: func.slot_types.clone() };
        Self {
            ctx,
            func,
            summaries,
            wanted: plan.clone(),
            plan,
            state: State::new(slots.types.len(), func.params.len()),
            slots,
            field_names: field_names(func),
            hidden: HashMap::new(),
            scopes: Vec::new(),
            declared: HashMap::new(),
            arenas: HashSet::new(),
            loops: Vec::new(),
            loop_heads: HashMap::new(),
            cleared: Vec::new(),
            pending: Vec::new(),
            replaced_field: None,
            summary: Summary::bottom(func),
            unchecked: BTreeSet::new(),
            doubts: Vec::new(),
            releasers: BTreeMap::new(),
            returns: Vec::new(),
            plain_moves: Vec::new(),
            storing: None,
            early_spans: HashMap::new(),
            unowned: None,
            now: Span::dummy(),
            broken_copy: None,
            owned_copies: false,
            last_id: 0,
            manages_cells: ctx.types.manages_cells(&func.key),
        }
    }

    fn run(&mut self) -> Result<Vec<TStmt>, CompileError> {
        let mut out = Vec::new();
        self.check_owners()?;
        self.open_scope(false);
        for (index, (_, slot, ty)) in self.func.params.iter().enumerate() {
            self.enter_param(index, *slot, ty);
        }
        for &slot in &self.plan.partly_owned.clone() {
            let hidden = self.slots.add("__qed_owner", self.slots.types[slot].clone());
            self.hidden.insert(slot, hidden);
            let span = self.func.span;
            if self.state.slot(slot).is_owned() {
                out.push(store(hidden, self.slots.load(slot, span)));
            } else if self.declared.contains_key(&slot) {
                out.push(self.clear_slot(hidden, span));
            }
        }
        self.statements(&self.func.body, &mut out)?;
        let falls_through = self.state.live;
        self.close_scope(&mut out)?;
        if falls_through {
            self.note_exit();
        }
        self.finish_returns()?;
        if let Some(error) = self.unowned.take() {
            return Err(error);
        }
        Ok(out)
    }

    fn enter_param(&mut self, index: usize, slot: usize, ty: &Type) {
        self.declare(slot);
        if !self.ctx.types.tracks(ty) {
            return;
        }
        let owned = self.func.param_owned.get(index).copied().unwrap_or(false)
            || self.plan.consumed[index];
        if owned && self.ctx.types.has_drop(ty) {
            self.summary.params[index].consumes = true;
            self.state.set(slot, Val { taken: Some(fields::whole_param(index)), known: true, ..Val::owned() });
        } else {
            let loan = Loan::new(Root::Param(index), Reach::Whole, self.ctx.types.id(ty), None);
            let lent = self.ctx.types.is_data_enum(ty);
            self.state.set(slot, Val { lent, ..Val::borrowed(vec![loan]) });
        }
    }

    /// Runs `work`, whose output is thrown away, and restores the state.
    fn trial<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> T {
        let (state, slots, mark) = (self.state.clone(), self.slots.types.len(), self.temps_mark());
        let out = work(self);
        if let Some(scope) = self.scopes.last_mut() {
            scope.exits.truncate(mark);
        }
        self.declared.retain(|slot, _| *slot < slots);
        self.slots.truncate(slots);
        self.state = state;
        out
    }

    /// Statements that free the value in `slot`, which may be null.
    fn drop_code(&mut self, slot: usize) -> Vec<TStmt> {
        self.ctx.glue.borrow_mut().drop_slot(self.ctx.types, &mut self.slots, slot)
    }

    fn copy_string(&self, text: TExpr) -> TExpr {
        self.ctx.glue.borrow_mut().copy_string(text)
    }

    fn fresh_id(&mut self) -> u32 {
        self.last_id += 1;
        self.last_id
    }

    /// Reports use of dead values in an expression that is not emitted by this
    /// pass, such as a loop invariant.
    fn check_reads(&mut self, expr: &TExpr) -> Result<(), CompileError> {
        let mut result = Ok(());
        each_expr(expr, &mut |e| {
            if let (crate::sema::ir::TExprKind::LoadLocal(slot), true) = (&e.kind, result.is_ok()) {
                result = self.check_usable(*slot, e.span);
            }
        });
        result
    }

    /// Empties a slot: null, or tag -1 for an enum, or that in every field of a
    /// struct.
    fn clear_slot(&self, slot: usize, span: Span) -> TStmt {
        let ty = self.slots.types[slot].clone();
        if self.ctx.types.is_owner(&ty) {
            return TStmt::Block(self.clear_parts(&self.slots.load(slot, span)));
        }
        if self.ctx.types.is_aggregate(&ty) {
            return super::build::store_field(
                self.slots.load(slot, span),
                0,
                super::build::int(-1, span),
            );
        }
        super::build::store(slot, null(ty, span))
    }

    /// Loops over a changed container must not go on. `buffers` are parts of the
    /// object, or lie behind its plain pointers if `via` is set: those may lead
    /// to every other part of its owner as well.
    fn end_iterations(&mut self, object: &Val, buffers: &BTreeSet<Part>, via: bool, span: Span) {
        for (loan, (field, ty)) in object.loans.iter().flat_map(|l| buffers.iter().map(move |b| (l, *b))) {
            let tied = loan.reach.is_tied();
            let field = if loan.reach == Reach::Whole { field } else { loan.field };
            if let Root::Param(index) = loan.root {
                let effect = &mut self.summary.params[index];
                if tied && !via {
                    effect.changes.insert((field, ty));
                } else {
                    effect.changes_via.insert(ty);
                }
            }
            if !tied {
                continue;
            }
            // What two fields own is never the same.
            let field = field.filter(|_| !via);
            let hit = |l: &Loan| {
                l.root == loan.root && l.reach == Reach::Cells && l.ty == ty && may_match(l.field, field)
            };
            for slot in 0..self.func.slot_types.len() {
                let val = self.state.slot(slot);
                if self.slots.names[slot] == "__qed_for_data" && val.dead.is_none() && val.loans.iter().any(hit) {
                    let owner = self.root_name(loan.root);
                    self.state.slot_mut(slot).dead =
                        Some(Rc::new(Dead { owner, cause: Cause::Changed, span }));
                }
            }
        }
    }

    fn is_arena(&self, root: Root) -> bool {
        matches!(root, Root::Slot(slot) if self.arenas.contains(&slot))
    }

    /// True for a slot created by this pass.
    fn is_temp(&self, slot: usize) -> bool {
        slot >= self.func.slot_types.len()
    }
}

fn field_names(func: &TFunction) -> HashMap<usize, (usize, usize)> {
    let mut out: HashMap<usize, Option<(usize, usize)>> = func.params.iter().map(|p| (p.1, None)).collect();
    each_stmt_in(&func.body, &mut |stmt| {
        if let TStmt::StoreLocal { slot, value, .. } = stmt {
            let place = if out.contains_key(slot) { None } else { direct_field(value) };
            out.insert(*slot, place);
        }
    });
    out.into_iter().filter_map(|(slot, place)| Some((slot, place?))).collect()
}
