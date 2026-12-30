//! Links between the nodes of lists and trees, which a destructor follows in a
//! loop.

use crate::diagnostics::Span;
use crate::sema::ir::{TExpr, TStmt};
use crate::syntax::ast::{BinOp, Type};

use super::build::*;
use super::types::Types;

/// How the nodes of a list or a tree lead to each other: by a pointer, or by an
/// enum such as `Option<*Node>` whose variants with these tags hold it.
pub(super) struct Link {
    pub ty: Type,
    /// Empty for a pointer.
    pub tags: Vec<i64>,
}

impl Link {
    /// Stores the node behind the link at `offset` in `next`, or null.
    pub fn find(&self, object: &TExpr, offset: usize, next: usize, node: &Type) -> Vec<TStmt> {
        if self.tags.is_empty() {
            return vec![store(next, field(object.clone(), offset, node.clone()))];
        }
        let mut out = vec![store(next, null(node.clone(), Span::dummy()))];
        for tag in &self.tags {
            let active = compare(BinOp::Eq, field(object.clone(), offset, Type::Int), int(*tag, Span::dummy()));
            out.push(when(active, vec![store(next, field(object.clone(), offset + 8, node.clone()))], None));
        }
        out
    }
}

/// The links of a node of type `node`: the last one and the others. They are of
/// one type, plain pointers if there are any.
pub(super) fn links(types: &Types, fields: &[(usize, Type)], node: &Type) -> (Option<Link>, Option<usize>, Vec<usize>) {
    let link_of = |ty: &Type| {
        let Type::Enum(key, _) = ty else {
            return (ty == node).then(|| Link { ty: ty.clone(), tags: Vec::new() });
        };
        // An enum without payloads is a number and has no layout.
        let variants = types.layouts.get(key)?.enum_variants.iter();
        let tags: Vec<i64> = variants.filter(|(_, p)| p.as_ref() == Some(node)).map(|(tag, _)| *tag).collect();
        (!tags.is_empty()).then(|| Link { ty: ty.clone(), tags })
    };
    let pointer = fields.iter().rev().find(|(_, ty)| ty == node);
    let chosen = pointer.or_else(|| fields.iter().rev().find(|(_, ty)| link_of(ty).is_some()));
    let Some((last, ty)) = chosen else { return (None, None, Vec::new()) };
    let others = fields.iter().filter(|(at, other)| at != last && other == ty).map(|(at, _)| *at);
    (link_of(ty), Some(*last), others.collect())
}
