use crate::diagnostics::Span;

#[derive(Debug, Clone, PartialEq)]
pub enum TokenKind {
    // Literals & identifiers
    Int(i64),
    /// A decimal number that only a `u64` holds.
    BigInt(u64),
    Float(f64),
    Str(String),
    FStr(String),
    Ident(String),

    // Keywords
    Fn,
    Extern,
    Struct,
    Enum,
    Const,
    Match,
    Let,
    If,
    Else,
    While,
    For,
    Return,
    Break,
    Continue,
    Import,
    As,
    New,
    Make,
    Null,
    True,
    False,
    Test,
    Requires,
    Ensures,
    Invariant,
    Prove,
    Defer,
    Arena,
    Move,
    Own,
    Impl,
    In,

    // Punctuation
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Comma,
    Semicolon,
    Colon,
    Dot,
    DotDot,   // ..
    Ellipsis, // ...
    Arrow,    // ->
    FatArrow, // =>

    // Operators
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Amp,
    Pipe,
    Caret,
    Tilde,
    Question,
    Shl,
    Shr,
    Eq,
    PlusEq,
    MinusEq,
    StarEq,
    SlashEq,
    PercentEq,
    AmpEq,
    PipeEq,
    CaretEq,
    ShlEq,
    ShrEq,
    EqEq,
    BangEq,
    Lt,
    LtEq,
    Gt,
    GtEq,
    AndAnd,
    OrOr,
    Bang,

    Eof,
}

#[derive(Debug, Clone)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}
