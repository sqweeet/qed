//! `a[start..end]` on slices, `Vec` and `str`: a copy of this part.
use crate::diagnostics::{CompileError, Span};
use crate::sema::infer::to_source;
use crate::sema::ir::*;
use crate::syntax::ast::*;

use super::{make, FnChecker};

/// Names that a program cannot write.
const BASE: &str = "base of the range";
const START: &str = "start of the range";
const END: &str = "end of the range";
const LEN: &str = "length behind the range";
pub(crate) const COPY: &str = "copy of the range";
const AT: &str = "position in the range";

impl FnChecker<'_> {
    /// Written out:
    /// `{ let base = a; let start = 1; let end = 3; prove(0 <= start && start <= end && end <= base.len);
    ///    let copy = make(T, end - start); for at in 0..copy.len { copy[at] = base[start + at]; } copy }`
    pub(super) fn check_range(
        &mut self,
        base: &Expr,
        start: Option<&Expr>,
        end: Option<&Expr>,
        span: Span,
    ) -> Result<TExpr, CompileError> {
        let expr = |kind| Expr { kind, span };
        let var = |name: &str| expr(ExprKind::Var(name.to_string()));
        let int = |value| expr(ExprKind::IntLit(value));
        let binary = |op, lhs, rhs| expr(ExprKind::Binary { op, lhs: Box::new(lhs), rhs: Box::new(rhs) });
        let bind = |name: &str, ty, init| Stmt::Let { name: name.to_string(), ty, init, span };
        let len = |name: &str| expr(ExprKind::FieldAccess { base: Box::new(var(name)), field: "len".to_string() });

        self.push_scope();
        let mut first = vec![self.check_stmt(&bind(BASE, None, base.clone()))?];
        let (_, ty) = self.lookup_var(BASE).expect("the variable of the statement above");
        let elem = match &ty {
            Type::Str => None,
            Type::Slice(elem) => Some((**elem).clone()),
            other => match self.vec_layout(other) {
                Some(vec) => Some(vec.elem),
                None if self.array_layout(other).is_some() => self.array_layout(other).map(|(elem, _)| elem),
                None => return Err(self.err("E0315", span, format!("a range needs a slice, a Vec or a str, found '{ty}'"))),
            },
        };

        // Nothing keeps a program from writing a negative number to `vec.len`.
        first.push(self.check_stmt(&bind(LEN, Some(Type::Int), len(BASE)))?);
        if matches!(ty, Type::Pointer(_)) {
            let zero = Stmt::Assign { target: AssignTarget::Var(LEN.to_string()), op: AssignOp::Assign, value: int(0), span };
            first.push(self.check_stmt(&Stmt::If {
                cond: binary(BinOp::Lt, var(LEN), int(0)),
                then_block: Block { stmts: vec![zero], span },
                else_branch: None,
                span,
            })?);
        }

        let in_order = binary(BinOp::Lte, int(0), var(START));
        let in_order = binary(BinOp::And, in_order, binary(BinOp::Lte, var(START), var(END)));
        let fits = binary(BinOp::And, in_order, binary(BinOp::Lte, var(END), var(LEN)));
        let failure = "range out of bounds: it needs 0 <= start <= end <= len".to_string();
        let mut stmts = vec![
            bind(START, Some(Type::Int), start.cloned().unwrap_or(int(0))),
            bind(END, Some(Type::Int), end.cloned().unwrap_or(var(LEN))),
            Stmt::Prove { cond: fits, raw_text: "0 <= start <= end <= len".to_string(), message: None, failure: Some(failure), span },
        ];
        let value = match elem {
            None => {
                let base = Box::new(var(BASE));
                let args = vec![var(START), var(END)];
                expr(ExprKind::MethodCall { base, name: "slice".to_string(), type_args: Vec::new(), args })
            }
            Some(elem) => {
                let owns = Type::Slice(Box::new(elem.clone())).owned_elements(self.struct_layouts).is_some();
                stmts.push(bind(make::LEN, Some(Type::Int), binary(BinOp::Sub, var(END), var(START))));
                stmts.push(bind(COPY, None, expr(ExprKind::MakeSlice { elem_ty: to_source(&elem), lens: vec![var(make::LEN)] })));
                let from = Box::new(binary(BinOp::Add, var(START), var(AT)));
                let value = expr(ExprKind::Index { base: Box::new(var(BASE)), index: from });
                let copy = Stmt::Assign {
                    target: AssignTarget::Index { base: var(COPY), index: var(AT) },
                    op: AssignOp::Assign,
                    value: match elem {
                        Type::Slice(_) => expr(ExprKind::Range { base: Box::new(value), start: None, end: None }),
                        // What the elements own is copied too, as it is for strings and rows.
                        Type::Str => value,
                        _ if owns => {
                            let (name, type_args, args) = ("clone".to_string(), Vec::new(), Vec::new());
                            expr(ExprKind::MethodCall { base: Box::new(value), name, type_args, args })
                        }
                        _ => value,
                    },
                    span,
                };
                stmts.push(Stmt::ForRange {
                    var: AT.to_string(),
                    start: int(0),
                    end: len(COPY),
                    invariants: Vec::new(),
                    body: Block { stmts: vec![copy], span },
                    span,
                });
                var(COPY)
            }
        };
        stmts.push(Stmt::Yield { value, span });
        let value = self.check_value(&Stmt::Block(Block { stmts, span }), None, span)?;
        self.pop_scope();
        let TExprKind::Move { slot } = value.kind else { unreachable!("a value waits in its slot") };
        // The base lives as long as the copy is made.
        let setup = self.setups.get_mut(&slot).expect("the statements of the value");
        let block = setup.pop().expect("the block above");
        first.push(block);
        setup.push(TStmt::Block(first));
        Ok(value)
    }
}
