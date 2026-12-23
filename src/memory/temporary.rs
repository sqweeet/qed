use super::{state::DropKind, MemoryConfig};
use crate::diagnostics::Span;
use crate::sema::ir::{TExpr, TExprKind, TFunction, TStmt};
use crate::syntax::ast::Type;

/// Lower `make_buffer().len` to a consuming call at the original evaluation
/// site. Hoisting the buffer into a statement before a loop or a short-circuit
/// expression would change how often the producer runs. Reuse one small
/// function per type, with the same drops as a named local.
pub(super) fn take_len(
    helpers: &mut Vec<TFunction>,
    value: TExpr,
    drop: DropKind,
    cfg: MemoryConfig,
) -> TExpr {
    let helper = match helpers.iter().position(|f| f.slot_types[0] == value.ty) {
        Some(i) => &helpers[i],
        None => {
            let name = format!("_qed_take_len_{}", helpers.len());
            helpers.push(len_function(name, value.ty.clone(), drop, cfg));
            helpers.last().unwrap()
        }
    };
    TExpr {
        span: value.span,
        ty: Type::Int,
        kind: TExprKind::Call {
            callee_key: helper.key.clone(),
            target_sym: helper.sym_name.clone(),
            args: vec![value],
            ret_is_i32: false,
            runtime_requires: Vec::new(),
        },
    }
}

fn len_function(name: String, ty: Type, drop: DropKind, cfg: MemoryConfig) -> TFunction {
    let span = Span::dummy();
    let input = Box::new(TExpr { kind: TExprKind::LoadLocal(0), ty: ty.clone(), span });
    let (kind, cleanup) = match drop {
        DropKind::Ptr { zero_bytes } => (
            TExprKind::StrLen { expr: input },
            TStmt::DropPtr { slot: 0, zero_bytes },
        ),
        DropKind::Slice { elem_size } => (
            TExprKind::SliceLen { slice: input },
            TStmt::DropSlice { slot: 0, elem_size, zeroize: cfg.zeroize },
        ),
        _ => unreachable!("only strings and slices have a length"),
    };
    TFunction {
        key: name.clone(),
        sym_name: name.clone(),
        name,
        file: String::new(),
        source: String::new(),
        span,
        is_entry_main: false,
        main_has_args: false,
        zero_stack: false,
        is_test: false,
        test_title: None,
        params: vec![("value".into(), 0, ty.clone())],
        param_owned: vec![true],
        slot_names: vec!["value".into(), "len".into()],
        slot_types: vec![ty, Type::Int],
        result_slot: None,
        return_type: Type::Int,
        requires: Vec::new(),
        ensures: Vec::new(),
        body: vec![
            TStmt::StoreLocal { slot: 1, value: TExpr { kind, ty: Type::Int, span }, span },
            cleanup,
            TStmt::Return {
                value: Some(TExpr { kind: TExprKind::LoadLocal(1), ty: Type::Int, span }),
                span,
                runtime_ensures: Vec::new(),
            },
        ],
    }
}
