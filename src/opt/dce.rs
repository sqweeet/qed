use crate::sema::ir::TStmt;

/// Removes unreachable statements after `return`, `break`, and `continue`,
/// and flattens trivial nested blocks.
pub fn eliminate_dead_code(stmts: &mut Vec<TStmt>) {
    let old = std::mem::take(stmts);
    for stmt in old {
        match stmt {
            TStmt::Block(mut inner) => {
                eliminate_dead_code(&mut inner);
                for s in inner {
                    let is_term = is_terminator(&s);
                    stmts.push(s);
                    if is_term {
                        return;
                    }
                }
            }
            TStmt::If {
                cond,
                mut then_body,
                mut else_body,
                span,
            } => {
                eliminate_dead_code(&mut then_body);
                if let Some(ref mut eb) = else_body {
                    eliminate_dead_code(eb);
                }
                let both_term = ends_with_terminator(&then_body)
                    && else_body.as_ref().is_some_and(|eb| ends_with_terminator(eb));
                stmts.push(TStmt::If {
                    cond,
                    then_body,
                    else_body,
                    span,
                });
                if both_term {
                    return;
                }
            }
            TStmt::While {
                cond,
                invariants,
                mut body,
                span,
            } => {
                eliminate_dead_code(&mut body);
                stmts.push(TStmt::While {
                    cond,
                    invariants,
                    body,
                    span,
                });
            }
            TStmt::For {
                init,
                cond,
                step,
                invariants,
                mut body,
                span,
                iter_source,
            } => {
                eliminate_dead_code(&mut body);
                stmts.push(TStmt::For {
                    init,
                    cond,
                    step,
                    invariants,
                    body,
                    span,
                    iter_source,
                });
            }
            TStmt::Prove {
                emit_runtime_check: false,
                ..
            } => {
                // Proven at compile time: zero runtime instructions
            }
            other => {
                let is_term = is_terminator(&other);
                stmts.push(other);
                if is_term {
                    return;
                }
            }
        }
    }
}

fn is_terminator(stmt: &TStmt) -> bool {
    matches!(stmt, TStmt::Return { .. } | TStmt::Break | TStmt::Continue)
}

fn ends_with_terminator(stmts: &[TStmt]) -> bool {
    stmts.last().is_some_and(is_terminator)
}
