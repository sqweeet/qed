//! Which expressions can change what a neighbouring expression reads.
use super::ir::{TExpr, TExprKind};

/// True if evaluating `e` can run user code, print or free: anything another
/// operand of the same QED expression could observe.
pub fn has_effects(e: &TExpr) -> bool {
    match &e.kind {
        TExprKind::Call { .. }
        | TExprKind::CallIndirect { .. }
        | TExprKind::BuiltinPrint { .. }
        | TExprKind::BuiltinFree { .. } => true,
        TExprKind::Unary { expr, .. }
        | TExprKind::Cast { expr, .. }
        | TExprKind::StrLen { expr }
        | TExprKind::SliceLen { slice: expr }
        | TExprKind::SlicePtr { slice: expr }
        | TExprKind::NewArray { len: expr, .. }
        | TExprKind::MakeSlice { len: expr, .. }
        | TExprKind::FieldLoad { base: expr, .. } => has_effects(expr),
        TExprKind::Binary { lhs, rhs, .. } => has_effects(lhs) || has_effects(rhs),
        TExprKind::IndexLoad { base, index, .. } => has_effects(base) || has_effects(index),
        TExprKind::StrBuild { parts, .. } => parts.iter().any(has_effects),
        TExprKind::ArrayLit { elems, .. } => elems.iter().any(has_effects),
        TExprKind::NewStruct { field_inits, .. } => field_inits.iter().any(|f| has_effects(&f.2)),
        TExprKind::IntLit(_)
        | TExprKind::EncodedInt(_)
        | TExprKind::FloatLit(_)
        | TExprKind::BoolLit(_)
        | TExprKind::StrLit(_)
        | TExprKind::EncryptedStr { .. }
        | TExprKind::NullLit
        | TExprKind::LoadLocal(_)
        | TExprKind::Move { .. }
        | TExprKind::FuncRef { .. } => false,
    }
}
