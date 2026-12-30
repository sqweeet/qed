//! `Result<void, E>`: a variant without its payload has nothing to give back.
use crate::syntax::ast::*;

/// For a method that returns `T`, and `T` is `void`: `Ok(x) => { return x; }`
/// becomes `Ok => { return; }`.
pub(super) fn return_nothing(body: &mut Block) {
    for stmt in &mut body.stmts {
        let Stmt::Match { arms, .. } = stmt else { continue };
        for arm in arms {
            let MatchPattern::Any(parts) = &mut arm.pattern else { continue };
            let ([PatternPart { value: pattern, inner: None, .. }], [Stmt::Return { value, .. }]) =
                (parts.as_mut_slice(), arm.body.stmts.as_mut_slice())
            else {
                continue;
            };
            let ExprKind::MethodCall { base, name, args, .. } = &pattern.kind else { continue };
            let ([Expr { kind: ExprKind::Var(bound), .. }], Some(Expr { kind: ExprKind::Var(given), .. })) =
                (args.as_slice(), value.as_ref())
            else {
                continue;
            };
            if bound == given {
                pattern.kind = ExprKind::FieldAccess { base: base.clone(), field: name.clone() };
                *value = None;
            }
        }
    }
}
