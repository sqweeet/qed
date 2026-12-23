use std::collections::HashSet;

use crate::diagnostics::Span;
use crate::sema::ir::{FlattenedBlock, StateTransition, TExpr, TExprKind, TFunction, TStmt};
use crate::syntax::ast::{BinOp, Type};

use super::predicates::random_opaque_predicate;
use super::prng::Prng;

/// Converts a function's structured control flow (if/while/for/blocks) into a
/// flattened state machine with XOR-encoded state IDs, shuffled basic blocks,
/// decoy blocks, and mathematically proven opaque predicates.
pub fn flatten_function(func: &mut TFunction, rng: &mut Prng) {
    if func.body.is_empty() {
        return;
    }

    // Allocate internal state variable slot and scratch slot for decoy blocks
    let state_slot = func.slot_types.len();
    func.slot_names.push("__cff_state".to_string());
    func.slot_types.push(Type::Int);

    let decoy_slot = func.slot_types.len();
    func.slot_names.push("__cff_decoy".to_string());
    func.slot_types.push(Type::Int);

    let mut used_ids = HashSet::new();
    let entry_id = rng.unique_state_id(&mut used_ids);
    let exit_id = rng.unique_state_id(&mut used_ids);
    let xor_key = rng.next_i64() | 1;

    let mut builder = CfgBuilder {
        rng,
        used_ids,
        blocks: Vec::new(),
        loop_stack: Vec::new(),
        cur_id: entry_id,
        cur_stmts: Vec::new(),
    };

    let original_body = std::mem::take(&mut func.body);
    builder.lower_stmts(original_body);
    builder.finish_block(StateTransition::Goto {
        next: exit_id,
        opaque_fake: None,
    });

    // Generate 2 decoy blocks that look like real arithmetic work
    let mut decoy_ids = Vec::new();
    for _ in 0..2 {
        let did = builder.alloc_id();
        decoy_ids.push(did);
    }

    for (idx, &did) in decoy_ids.iter().enumerate() {
        let target = if idx + 1 < decoy_ids.len() {
            decoy_ids[idx + 1]
        } else {
            exit_id
        };
        let k = (builder.rng.next_i64() & 0x7FFF) | 3;
        let fake_stmt = TStmt::StoreLocal {
            slot: decoy_slot,
            value: TExpr {
                kind: TExprKind::Binary {
                    op: BinOp::Add,
                    lhs: Box::new(TExpr {
                        kind: TExprKind::LoadLocal(state_slot),
                        ty: Type::Int,
                        span: Span::dummy(),
                    }),
                    rhs: Box::new(TExpr {
                        kind: TExprKind::IntLit(k),
                        ty: Type::Int,
                        span: Span::dummy(),
                    }),
                    check_div_zero: false,
                },
                ty: Type::Int,
                span: Span::dummy(),
            },
            span: Span::dummy(),
        };
        builder.blocks.push(FlattenedBlock {
            state_id: did,
            stmts: vec![fake_stmt],
            transition: StateTransition::Goto {
                next: target,
                opaque_fake: None,
            },
        });
    }

    // Attach mathematical opaque predicates to Goto transitions, redirecting false paths to decoys
    let mut blocks = builder.blocks;
    for blk in &mut blocks {
        if let StateTransition::Goto { next, opaque_fake } = &mut blk.transition {
            if !decoy_ids.contains(&blk.state_id) && *next != exit_id {
                let pred = random_opaque_predicate(builder.rng);
                let fake_target = decoy_ids[(builder.rng.next_u64() as usize) % decoy_ids.len()];
                *opaque_fake = Some((pred, state_slot, fake_target));
            }
        }
    }

    // Shuffle all blocks (real + decoys) so original layout is completely destroyed
    builder.rng.shuffle(&mut blocks);

    func.body = vec![TStmt::StateMachine {
        state_slot,
        entry_id,
        exit_id,
        xor_key,
        blocks,
    }];
}

struct CfgBuilder<'a> {
    rng: &'a mut Prng,
    used_ids: HashSet<i64>,
    blocks: Vec<FlattenedBlock>,
    /// Stack of (continue_state_id, break_state_id)
    loop_stack: Vec<(i64, i64)>,
    cur_id: i64,
    cur_stmts: Vec<TStmt>,
}

impl<'a> CfgBuilder<'a> {
    fn alloc_id(&mut self) -> i64 {
        self.rng.unique_state_id(&mut self.used_ids)
    }

    fn finish_block(&mut self, transition: StateTransition) {
        let stmts = std::mem::take(&mut self.cur_stmts);
        self.blocks.push(FlattenedBlock {
            state_id: self.cur_id,
            stmts,
            transition,
        });
    }

    fn start_block(&mut self, id: i64) {
        self.cur_id = id;
        self.cur_stmts.clear();
    }

    fn lower_stmts(&mut self, stmts: Vec<TStmt>) {
        for stmt in stmts {
            self.lower_stmt(stmt);
        }
    }

    fn lower_stmt(&mut self, stmt: TStmt) {
        match stmt {
            TStmt::Block(inner) => self.lower_stmts(inner),
            TStmt::If { cond, then_body, else_body, .. } => {
                let then_id = self.alloc_id();
                let after_id = self.alloc_id();
                let else_id = if else_body.is_some() {
                    self.alloc_id()
                } else {
                    after_id
                };

                self.finish_block(StateTransition::Branch {
                    cond,
                    then_id,
                    else_id,
                });

                self.start_block(then_id);
                self.lower_stmts(then_body);
                self.finish_block(StateTransition::Goto {
                    next: after_id,
                    opaque_fake: None,
                });

                if let Some(ebody) = else_body {
                    self.start_block(else_id);
                    self.lower_stmts(ebody);
                    self.finish_block(StateTransition::Goto {
                        next: after_id,
                        opaque_fake: None,
                    });
                }

                self.start_block(after_id);
            }
            TStmt::While { cond, invariants, body, span } => {
                let cond_id = self.alloc_id();
                let body_id = self.alloc_id();
                let after_id = self.alloc_id();

                self.finish_block(StateTransition::Goto {
                    next: cond_id,
                    opaque_fake: None,
                });

                self.start_block(cond_id);
                for inv in invariants {
                    if inv.runtime_check {
                        self.cur_stmts.push(TStmt::Assert {
                            cond: inv.expr,
                            message: format!("loop invariant '{}' failed", inv.raw_text),
                            location: format!("line {}", span.line),
                            span: inv.span,
                        });
                    }
                }
                self.finish_block(StateTransition::Branch {
                    cond,
                    then_id: body_id,
                    else_id: after_id,
                });

                self.loop_stack.push((cond_id, after_id));
                self.start_block(body_id);
                self.lower_stmts(body);
                self.finish_block(StateTransition::Goto {
                    next: cond_id,
                    opaque_fake: None,
                });
                self.loop_stack.pop();

                self.start_block(after_id);
            }
            TStmt::For { init, cond, step, invariants, body, span, iter_source: _ } => {
                if let Some(init_stmt) = init {
                    self.lower_stmt(*init_stmt);
                }

                let cond_id = self.alloc_id();
                let body_id = self.alloc_id();
                let step_id = self.alloc_id();
                let after_id = self.alloc_id();

                self.finish_block(StateTransition::Goto {
                    next: cond_id,
                    opaque_fake: None,
                });

                self.start_block(cond_id);
                for inv in invariants {
                    if inv.runtime_check {
                        self.cur_stmts.push(TStmt::Assert {
                            cond: inv.expr,
                            message: format!("loop invariant '{}' failed", inv.raw_text),
                            location: format!("line {}", span.line),
                            span: inv.span,
                        });
                    }
                }
                if let Some(c) = cond {
                    self.finish_block(StateTransition::Branch {
                        cond: c,
                        then_id: body_id,
                        else_id: after_id,
                    });
                } else {
                    self.finish_block(StateTransition::Goto {
                        next: body_id,
                        opaque_fake: None,
                    });
                }

                self.loop_stack.push((step_id, after_id));
                self.start_block(body_id);
                self.lower_stmts(body);
                self.finish_block(StateTransition::Goto {
                    next: step_id,
                    opaque_fake: None,
                });
                self.loop_stack.pop();

                self.start_block(step_id);
                if let Some(step_stmt) = step {
                    self.lower_stmt(*step_stmt);
                }
                self.finish_block(StateTransition::Goto {
                    next: cond_id,
                    opaque_fake: None,
                });

                self.start_block(after_id);
            }
            TStmt::Break => {
                let (_, break_id) = *self.loop_stack.last().expect("break outside loop");
                self.finish_block(StateTransition::Goto {
                    next: break_id,
                    opaque_fake: None,
                });
                let dead_id = self.alloc_id();
                self.start_block(dead_id);
            }
            TStmt::Continue => {
                let (cont_id, _) = *self.loop_stack.last().expect("continue outside loop");
                self.finish_block(StateTransition::Goto {
                    next: cont_id,
                    opaque_fake: None,
                });
                let dead_id = self.alloc_id();
                self.start_block(dead_id);
            }
            ret @ TStmt::Return { .. } => {
                self.cur_stmts.push(ret);
                self.finish_block(StateTransition::Exit);
                let dead_id = self.alloc_id();
                self.start_block(dead_id);
            }
            simple => {
                self.cur_stmts.push(simple);
            }
        }
    }
}
