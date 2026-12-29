//! Integer types narrower than `int`. A value of such a type always lies in
//! its range: every operation computes in 64 bits, as `int` does, and keeps
//! the lowest bits of the result.

use super::ast::Type;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Narrow {
    I8,
    /// A `u8` or `bool` in a field with C layout. The type `u8` itself is
    /// `Type::U8`, whose fields take a word in the structs of QED.
    U8,
    I16,
    U16,
    I32,
    U32,
}

impl Narrow {
    /// The types with a name of their own.
    pub const ALL: [Narrow; 5] = [Self::I8, Self::I16, Self::U16, Self::I32, Self::U32];

    pub fn parse(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|n| n.name() == name)
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::I8 => "i8",
            Self::U8 => "u8",
            Self::I16 => "i16",
            Self::U16 => "u16",
            Self::I32 => "i32",
            Self::U32 => "u32",
        }
    }

    pub fn bytes(self) -> usize {
        match self {
            Self::I8 | Self::U8 => 1,
            Self::I16 | Self::U16 => 2,
            Self::I32 | Self::U32 => 4,
        }
    }

    pub fn is_signed(self) -> bool {
        matches!(self, Self::I8 | Self::I16 | Self::I32)
    }

    pub fn min(self) -> i64 {
        if self.is_signed() { -(1 << (self.bytes() * 8 - 1)) } else { 0 }
    }

    pub fn max(self) -> i64 {
        (1 << (self.bytes() * 8 - usize::from(self.is_signed()))) - 1
    }

    /// The lowest bits of `v` read as a number of this type.
    pub fn wrap(self, v: i64) -> i64 {
        match self {
            Self::I8 => i64::from(v as i8),
            Self::U8 => i64::from(v as u8),
            Self::I16 => i64::from(v as i16),
            Self::U16 => i64::from(v as u16),
            Self::I32 => i64::from(v as i32),
            Self::U32 => i64::from(v as u32),
        }
    }

    /// The type of the same size without a sign.
    pub fn unsigned(self) -> Type {
        match self {
            Self::I8 | Self::U8 => Type::U8,
            Self::I16 | Self::U16 => Type::Narrow(Self::U16),
            Self::I32 | Self::U32 => Type::Narrow(Self::U32),
        }
    }
}
