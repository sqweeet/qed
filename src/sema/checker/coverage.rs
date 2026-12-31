//! Which values the arms of a `match` take: what is missing, which arm is never
//! reached, and which enums must hold one of their variants for that.
use crate::sema::ir::*;
use crate::syntax::ast::*;

use super::pattern::{Pat, Shape, NONE};
use super::FnChecker;

/// With more enums in one `match`, each of them counts on its own.
const MOST_ENUMS: usize = 5;

impl FnChecker<'_> {
    /// The arms above take every value of this one. A number that is no variant
    /// counts: after an arm for each variant, `_` still takes those.
    pub(super) fn is_unreachable(&self, rows: &[Vec<Pat>], shape: &Shape, row: &[Pat]) -> bool {
        let open = self.tested_enums(rows.iter().flatten().chain(row));
        self.missing(rows, std::slice::from_ref(shape), row, &open).is_none()
    }

    /// The enums that the last arm relies on. It takes a value
    /// it should not take only if all enums of one of these groups hold a number
    /// that is no variant. No group: the arms take such numbers too.
    pub(super) fn relied_enums(&self, rows: &[Vec<Pat>], shape: &Shape) -> Vec<Vec<Type>> {
        let tested = self.tested_enums(rows.iter().flatten());
        let is_missed = |open: &[Type]| self.missing(rows, std::slice::from_ref(shape), &[NONE], open).is_some();
        if tested.is_empty() || !is_missed(&tested) {
            return Vec::new();
        }
        if tested.len() > MOST_ENUMS {
            return tested.into_iter().map(|ty| vec![ty]).collect();
        }
        let mut sets: Vec<u32> = (1..1 << tested.len()).collect();
        sets.sort_by_key(|set| set.count_ones());
        let mut smallest: Vec<u32> = Vec::new();
        let types = |set: u32| tested.iter().enumerate().filter(|(i, _)| set >> i & 1 == 1).map(|(_, ty)| ty.clone()).collect::<Vec<_>>();
        for set in sets {
            if smallest.iter().all(|known| known & set != *known) && is_missed(&types(set)) {
                smallest.push(set);
            }
        }
        smallest.into_iter().map(types).collect()
    }

    /// A value that `wanted` takes and no row does, one text for each column.
    /// The enums in `open` may also hold a number that is no variant.
    pub(super) fn missing(&self, rows: &[Vec<Pat>], shapes: &[Shape], wanted: &[Pat], open: &[Type]) -> Option<Vec<String>> {
        let Some(shape) = shapes.first() else { return rows.is_empty().then(Vec::new) };
        let (rest, others) = (&shapes[1..], &wanted[1..]);
        if let Pat::Or(parts) = &wanted[0] {
            let with = |part: &Pat| [std::slice::from_ref(part), others].concat();
            return parts.iter().find_map(|part| self.missing(rows, shapes, &with(part), open));
        }
        let mut flat = Vec::new();
        rows.iter().for_each(|row| spread(row, &mut flat));
        // Every value of the column by its number, with the types of its parts.
        let cases: Option<Vec<(i64, String, Vec<Shape>)>> = match shape {
            Shape::Parts(types) => Some(vec![(0, String::new(), types.iter().cloned().map(Shape::Of).collect())]),
            Shape::Of(Type::Bool) => Some(vec![(0, "false".into(), vec![]), (1, "true".into(), vec![])]),
            Shape::Of(ty @ Type::Enum(key, _)) => self.find_enum_def_by_key(key).map(|def| {
                let case = |(name, tag): &(String, i64)| {
                    (*tag, name.clone(), self.payload_type(ty, *tag).into_iter().map(Shape::Of).collect())
                };
                let other = open.contains(ty).then(|| (other_number(def), "another number".to_string(), Vec::new()));
                def.variants.iter().map(case).chain(other).collect()
            }),
            Shape::Of(ty) => self
                .tuple_parts(ty)
                .map(|parts| vec![(0, String::new(), parts.into_iter().map(|(ty, _)| Shape::Of(ty)).collect())]),
        };
        let Some(cases) = cases else {
            // Numbers and text: the same constant, or a pattern for all.
            let is_same = |row: &Pat| match (row, &wanted[0]) {
                (Pat::Any(_), _) => true,
                (Pat::Value(TExpr { kind: TExprKind::StrLit(a), .. }), Pat::Value(TExpr { kind: TExprKind::StrLit(b), .. })) => a == b,
                (row, wanted) => row.number().is_some() && row.number() == wanted.number(),
            };
            let rows: Vec<_> = flat.iter().filter(|row| is_same(&row[0])).map(|row| row[1..].to_vec()).collect();
            let mut found = self.missing(&rows, rest, others, open)?;
            found.insert(0, "_".to_string());
            return Some(found);
        };
        for (tag, name, parts) in cases {
            let Some(first) = narrow(&wanted[0], tag, parts.len()) else { continue };
            let rows: Vec<_> =
                flat.iter().filter_map(|row| Some([narrow(&row[0], tag, parts.len())?, row[1..].to_vec()].concat())).collect();
            let shapes = [&parts[..], rest].concat();
            if let Some(mut found) = self.missing(&rows, &shapes, &[&first[..], others].concat(), open) {
                let after = found.split_off(parts.len());
                let text = if parts.is_empty() { name } else { format!("{name}({})", found.join(", ")) };
                return Some(std::iter::once(text).chain(after).collect());
            }
        }
        None
    }

    /// The enums whose numbers the patterns compare and that may hold a number
    /// of no variant: those without payloads, and those without a variant 0.
    fn tested_enums<'p>(&self, patterns: impl Iterator<Item = &'p Pat>) -> Vec<Type> {
        let mut found: Vec<Type> = Vec::new();
        let mut work: Vec<&Pat> = patterns.collect();
        while let Some(pattern) = work.pop() {
            let tested = match pattern {
                Pat::Tuple(parts) | Pat::Or(parts) => {
                    work.extend(parts);
                    continue;
                }
                Pat::Variant { of, payload, .. } => {
                    work.extend(payload.as_deref());
                    Some(of).filter(|ty| self.can_be_empty(ty))
                }
                Pat::Value(value) => Some(&value.ty).filter(|ty| matches!(ty, Type::Enum(..))),
                Pat::Any(_) | Pat::Range { .. } => None,
            };
            if let Some(ty) = tested.filter(|ty| !found.contains(ty)) {
                found.push(ty.clone());
            }
        }
        found
    }

    pub(super) fn can_be_empty(&self, ty: &Type) -> bool {
        matches!(ty, Type::Enum(key, _) if self.find_enum_def_by_key(key).is_some_and(EnumDef::can_be_empty))
    }
}

/// A number that no variant has.
fn other_number(def: &EnumDef) -> i64 {
    (0..).find(|number| def.variants.iter().all(|(_, tag)| tag != number)).expect("an enum has few variants")
}

/// One row for each alternative in the first column.
fn spread(row: &[Pat], out: &mut Vec<Vec<Pat>>) {
    match &row[0] {
        Pat::Or(parts) => parts.iter().for_each(|part| spread(&[std::slice::from_ref(part), &row[1..]].concat(), out)),
        _ => out.push(row.to_vec()),
    }
}

/// The parts of the pattern for values of this case, or None if it takes none.
fn narrow(pattern: &Pat, tag: i64, count: usize) -> Option<Vec<Pat>> {
    match pattern {
        Pat::Any(_) => Some(vec![NONE; count]),
        Pat::Tuple(parts) => Some(parts.clone()),
        Pat::Variant { tag: own, payload, .. } if *own == tag => Some(payload.iter().map(|p| (**p).clone()).collect()),
        Pat::Value(_) if pattern.number() == Some(tag) => Some(Vec::new()),
        _ => None,
    }
}
