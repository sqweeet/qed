//! Struct literals of numbers. A store for every number of a large inline array
//! makes the C compiler split the memory into as many variables, and the time
//! for that grows much faster than the program. Such a literal is copied from
//! constant data instead.
use crate::sema::ir::{TExpr, TExprKind};
use crate::syntax::ast::Type;

use super::alias;
use super::CGen;

/// Below this many numbers separate stores run up to 40% faster than a copy.
const LARGE: usize = 128;
/// Many small literals in one function cost as much time as a large one.
const PER_FUNCTION: usize = 512;

impl CGen<'_> {
    /// The name of constant data with the bytes of a large struct literal.
    pub(super) fn constant(&mut self, size: usize, inits: &[(usize, Type, TExpr)]) -> Option<String> {
        let count = numbers(inits);
        if count < LARGE && self.stores + count <= PER_FUNCTION {
            return None;
        }
        let mut bytes = vec![0; size];
        self.fill(&mut bytes, inits)?;
        let name = format!("k{}", self.id());
        // Supported targets are little endian, and the text is short this way.
        let words: Vec<String> = bytes.chunks(8).map(|chunk| {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            format!("{:#x}", u64::from_le_bytes(word))
        }).collect();
        self.line(&format!("static const unsigned long long {name}[] = {{ {} }};", words.join(", ")));
        Some(name)
    }

    fn fill(&self, bytes: &mut [u8], inits: &[(usize, Type, TExpr)]) -> Option<()> {
        for (offset, ty, value) in inits {
            let place = bytes.get_mut(*offset..)?;
            if self.is_agg(ty) {
                let TExprKind::NewStruct { field_inits, arena_slot: None, .. } = &value.kind else { return None };
                self.fill(place, field_inits)?;
                continue;
            }
            let word = word(value)?;
            // What a store of the field writes, see `CGen::field`.
            let data = match alias::memory(ty) {
                "many" => word.int()?.to_le_bytes().to_vec(),
                "u8" | "mi8" => word.int()?.to_le_bytes()[..1].to_vec(),
                "mi16" | "mu16" => word.int()?.to_le_bytes()[..2].to_vec(),
                "mi32" | "mu32" => word.int()?.to_le_bytes()[..4].to_vec(),
                "mdouble" => word.float()?.to_le_bytes().to_vec(),
                "mf32" => (word.float()? as f32).to_le_bytes().to_vec(),
                _ => return None,
            };
            place.get_mut(..data.len())?.copy_from_slice(&data);
        }
        Some(())
    }
}

/// How many stores a literal takes.
fn numbers(inits: &[(usize, Type, TExpr)]) -> usize {
    inits.iter().map(|(_, _, value)| match &value.kind {
        TExprKind::NewStruct { field_inits, arena_slot: None, .. } => numbers(field_inits),
        _ => 1,
    }).sum()
}

#[derive(Clone, Copy)]
enum Word {
    Int(i64),
    Float(f64),
}

impl Word {
    fn int(self) -> Option<i64> {
        if let Word::Int(n) = self { Some(n) } else { None }
    }

    /// The bits of a NaN are the choice of the C compiler.
    fn float(self) -> Option<f64> {
        if let Word::Float(x) = self { Some(x).filter(|x| !x.is_nan()) } else { None }
    }
}

fn word(e: &TExpr) -> Option<Word> {
    match &e.kind {
        TExprKind::IntLit(n) => Some(Word::Int(*n)),
        TExprKind::BoolLit(b) => Some(Word::Int(*b as i64)),
        TExprKind::FloatLit(x) => Some(Word::Float(*x)),
        // `backend::clayout` makes this for the field of a C struct.
        TExprKind::Cast { expr, from_ty: Type::Bool, to_ty: Type::Int } => word(expr),
        _ => None,
    }
}
