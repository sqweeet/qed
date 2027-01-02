//! Scopes: who is dropped where, and temporaries that live until the end of
//! a statement.

use std::rc::Rc;

use crate::diagnostics::{CompileError, Span};
use crate::sema::ir::{TExpr, TStmt};

use super::super::build::store;
use super::super::state::{end_loans_of, Ending, Except};
use super::super::value::{Cause, Dead, Loan, Owns, Pieces, Reach, Root, Val};
use super::borrow::RootGone;
use super::{Analyzer, Operand, Res};

/// Something to do when a scope ends, in reverse order of appearance.
#[derive(Clone, Copy)]
pub(super) enum Exit<'a> {
    Leave(usize),
    Run(&'a TStmt),
    EndArena(usize),
}

pub(super) struct Scope<'a> {
    pub exits: Vec<Exit<'a>>,
    pub is_loop_body: bool,
}

impl<'a> Analyzer<'a> {
    pub(super) fn open_scope(&mut self, is_loop_body: bool) {
        self.scopes.push(Scope { exits: Vec::new(), is_loop_body });
    }

    pub(super) fn close_scope(&mut self, out: &mut Vec<TStmt>) -> Result<(), CompileError> {
        if self.state.live {
            self.leave(self.scopes.len() - 1, out)?;
        }
        let depth = self.scopes.len() - 1;
        self.scopes.pop();
        self.declared.retain(|_, at| *at < depth);
        Ok(())
    }

    /// Lowers a nested block in a scope of its own.
    pub(super) fn block(&mut self, body: &'a [TStmt]) -> Result<Vec<TStmt>, CompileError> {
        let mut out = Vec::new();
        self.open_scope(false);
        self.statements(body, &mut out)?;
        self.close_scope(&mut out)?;
        Ok(out)
    }

    /// Emits the cleanups of all scopes from the innermost down to `depth`,
    /// except the first `kept` of the last one. Deferred statements run before
    /// anything is freed: they may use values of later variables and of inner
    /// blocks.
    pub(super) fn run_exits(&mut self, depth: usize, kept: usize, out: &mut Vec<TStmt>) -> Result<(), CompileError> {
        let innermost = self.scopes.len() - 1;
        let mark = self.scopes[innermost].exits.len();
        let levels: Vec<Vec<Exit>> = (depth..=innermost)
            .rev()
            .map(|level| self.scopes[level].exits[if level == depth { kept } else { 0 }..].to_vec())
            .collect();
        for exit in levels.iter().flat_map(|exits| exits.iter().rev()) {
            if let Exit::Run(deferred) = exit {
                self.statement(deferred, out)?;
            }
        }
        // Temporaries of the deferred statements that are still in use.
        let temps = self.scopes[innermost].exits.split_off(mark);
        self.free_exits(&temps, out);
        levels.iter().for_each(|exits| self.free_exits(exits, out));
        self.forget_exits(&temps);
        Ok(())
    }

    /// Frees the owned parameters.
    pub(super) fn free_params(&mut self, out: &mut Vec<TStmt>) {
        let params = self.scopes[0].exits[..self.func.params.len()].to_vec();
        self.free_exits(&params, out);
    }

    fn free_exits(&mut self, exits: &[Exit<'a>], out: &mut Vec<TStmt>) {
        for exit in exits.iter().rev() {
            match *exit {
                Exit::Leave(slot) => {
                    if self.state.slot(slot).is_owned() {
                        if self.state.absent.contains(&slot) {
                            self.state.slot_mut(slot).taken = None;
                        }
                        self.drop_owner(slot, out);
                    }
                }
                Exit::EndArena(slot) => {
                    out.push(TStmt::ArenaDestroy { arena_slot: slot, zeroize: self.ctx.zeroize });
                }
                Exit::Run(_) => {}
            }
        }
    }

    /// The slots are gone, and so are all borrows from them.
    fn forget_exits(&mut self, exits: &[Exit<'a>]) {
        let borrowed = self.state.borrowed_slots();
        for exit in exits {
            let (slot, cause) = match *exit {
                Exit::Leave(slot) => (slot, Cause::LeftScope),
                Exit::EndArena(slot) => (slot, Cause::ArenaEnded),
                Exit::Run(_) => continue,
            };
            if borrowed.contains(&slot) {
                self.end_root(slot, cause, Span::dummy());
            }
            self.end_early(slot);
            self.state.set(slot, Val::none());
        }
    }

    /// Runs the cleanups and forgets the slots of the scopes that end.
    pub(super) fn leave(&mut self, depth: usize, out: &mut Vec<TStmt>) -> Result<(), CompileError> {
        if self.scopes[depth..].iter().all(|s| s.exits.is_empty()) {
            return Ok(());
        }
        self.settle_pieces();
        self.run_exits(depth, 0, out)?;
        for level in depth..self.scopes.len() {
            self.forget_exits(&self.scopes[level].exits.clone());
        }
        Ok(())
    }

    /// All borrows from `slot` end: its value moved, was freed, or went away.
    pub(super) fn end_root(&mut self, slot: usize, cause: Cause, span: Span) {
        let root = Root::Slot(slot);
        self.leave_behind(root);
        let dead = Rc::new(Dead { owner: self.root_name(root), cause, span });
        self.end_loans(&RootGone(root), &dead, Except::default());
        self.unroot(root);
        self.forget_fields(root);
    }

    pub(super) fn unroot(&mut self, root: Root) {
        if let Root::Slot(slot) = root {
            self.end_early(slot);
        }
        self.state.unroot(root);
        self.pending.iter_mut().for_each(|operand| super::super::state::unroot(&mut operand.val, root));
    }

    pub(super) fn end_loans(&mut self, ending: &dyn Ending, dead: &Rc<Dead>, except: Except) {
        if self.loops.iter().any(|l| l.element != 0) {
            let ended = self.state.ended_spots(ending);
            self.loops.iter_mut().for_each(|l| l.ended.extend(&ended));
        }
        self.state.end_loans(ending, dead, except);
        for Operand { val, slot } in &mut self.pending {
            let spare = except.spares(*slot, val, &self.state.above);
            end_loans_of(val, Root::Holder, ending, dead, spare);
        }
    }

    pub(super) fn declare(&mut self, slot: usize) {
        let depth = self.scopes.len() - 1;
        self.declared.insert(slot, depth);
        self.scopes[depth].exits.push(Exit::Leave(slot));
    }

    /// Frees what `slot` owns.
    pub(super) fn drop_owner(&mut self, slot: usize, out: &mut Vec<TStmt>) {
        self.note_slot_freed(slot);
        self.taken_gone(slot, Cause::LeftScope, self.now);
        if self.state.slot(slot).owns == Owns::No {
            let types = self.ctx.types;
            let code = self.ctx.glue.borrow_mut().drop_text(types, &mut self.slots, slot);
            return out.extend(code);
        }
        let owner = self.hidden.get(&slot).copied().unwrap_or(slot);
        if self.state.slot(slot).buffer {
            return out.push(TStmt::DropPtr { slot: owner, zero_bytes: None });
        }
        out.extend(self.drop_code(owner));
    }

    /// Saves a value in a new slot without giving it an owner.
    pub(super) fn spill(&mut self, value: TExpr, out: &mut Vec<TStmt>) -> TExpr {
        let span = value.span;
        let slot = self.slots.add("__qed_temp", value.ty.clone());
        out.push(store(slot, value));
        self.slots.load(slot, span)
    }

    /// Gives an owned temporary to the current scope and borrows it.
    pub(super) fn keep_temp(&mut self, res: Res, out: &mut Vec<TStmt>) -> Res {
        if !res.val.is_owned() {
            return res;
        }
        let ty = res.expr.ty.clone();
        if !self.ctx.types.has_drop(&ty) {
            let raw = Val { owns: Owns::No, raw: true, ..res.val };
            return Res { expr: res.expr, val: raw };
        }
        let expr = self.spill(res.expr, out);
        let slot = self.slots.types.len() - 1;
        self.declare(slot);
        self.state.set(slot, res.val);
        let val = self.borrow_slot(slot);
        Res { expr, val }
    }

    /// The value of an owning slot as somebody else sees it.
    pub(super) fn borrow_slot(&self, slot: usize) -> Val {
        let known = self.state.slot(slot);
        let ty = self.ctx.types.id(&self.slots.types[slot]);
        let mut val =
            Val { owns: Owns::No, text: false, gone: None, held: Vec::new(), pieces: Pieces::new(), ..(*known).clone() };
        val.lent |= self.ctx.types.is_data_enum(&self.slots.types[slot]);
        val.add_loan(Loan::new(Root::Slot(slot), Reach::Whole, ty, None));
        val
    }

    /// Marks the start of a statement for `drop_temps`.
    pub(super) fn temps_mark(&self) -> usize {
        self.scopes.last().map_or(0, |s| s.exits.len())
    }

    pub(super) fn has_temps(&self, mark: usize) -> bool {
        self.scopes.last().is_some_and(|s| {
            s.exits[mark..].iter().any(|e| matches!(*e, Exit::Leave(slot) if self.is_temp(slot)))
        })
    }

    /// Frees temporaries created since `mark` that nothing points into.
    pub(super) fn drop_temps(&mut self, mark: usize, out: &mut Vec<TStmt>) {
        if !self.state.live || !self.has_temps(mark) {
            return;
        }
        let depth = self.scopes.len() - 1;
        let borrowed = self.state.borrowed_slots();
        let recent = self.scopes[depth].exits.split_off(mark);
        let mut kept = Vec::new();
        for exit in recent.into_iter().rev() {
            match exit {
                Exit::Leave(slot) if self.is_temp(slot) && !borrowed.contains(&slot) => {
                    if self.state.slot(slot).is_owned() {
                        self.drop_owner(slot, out);
                    }
                    self.state.set(slot, Val::none());
                    self.declared.remove(&slot);
                }
                other => kept.push(other),
            }
        }
        kept.reverse();
        self.scopes[depth].exits.extend(kept);
    }
}
