use std::fmt;

use crate::diagnostics::Span;

pub use super::number::Narrow;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Type {
    Int,   // i64
    U8,    // unsigned byte (0..255)
    /// `i8`, `i16`, `u16`, `i32`, `u32`: packed in memory, 64 bits elsewhere.
    Narrow(Narrow),
    Float, // f64
    F32,
    Bool,
    Str, // const char*
    Ptr, // opaque void*
    Void,
    Pointer(Box<Type>),
    /// Bounds-checked slice with `.len` and `.ptr` (`int[]`, `float[]`, `u8[]`)
    Slice(Box<Type>),
    /// Struct or unresolved named type (resolved to Struct or Enum in sema)
    Struct(Option<String>, String),
    /// Generic struct instantiation before monomorphization, e.g. `Vec<int>`
    Generic(Option<String>, String, Vec<Type>),
    /// Resolved enum type
    Enum(String, String),
    /// First-class function pointer type: `fn(T1, T2) -> R`
    Fn { params: Vec<Type>, ret: Box<Type> },
    /// `closure(T1, T2) -> R`: a function with the variables it uses. The
    /// expansion of generics turns it into an enum, see `sema/closures.rs`.
    Closure { params: Vec<Type>, ret: Box<Type> },
    Null,
}

/// The structs of `std/tuple.qed` are called `__Tuple2` and so on.
pub const TUPLE: &str = "__Tuple";

/// Ends the program, unless the program has something else with this name.
pub const PANIC: &str = "panic";

/// Variables that hold a tuple only to take it apart. No program can write
/// such a name.
pub const TUPLE_VAR: &str = "__tuple ";

pub fn tuple_name(count: usize) -> String {
    format!("{TUPLE}{count}")
}

impl Type {
    pub fn is_pointer_like(&self) -> bool {
        matches!(self, Type::Ptr | Type::Pointer(_) | Type::Null)
    }

    /// What a pointer leads to, or the type itself.
    pub fn pointee(&self) -> &Type {
        if let Type::Pointer(inner) = self { inner } else { self }
    }

    pub fn is_numeric(&self) -> bool {
        self.is_integer() || self.is_float()
    }

    pub fn is_integer(&self) -> bool {
        matches!(self, Type::Int | Type::U8 | Type::Narrow(_))
    }

    pub fn is_float(&self) -> bool {
        matches!(self, Type::Float | Type::F32)
    }

    /// The smallest and the largest number of an integer type.
    pub fn int_range(&self) -> Option<(i128, i128)> {
        match self {
            Type::Int => Some((i64::MIN.into(), i64::MAX.into())),
            Type::U8 => Some((0, 255)),
            Type::Narrow(n) => Some((n.min(), n.max())),
            _ => None,
        }
    }

    pub fn is_u64(&self) -> bool {
        *self == Type::Narrow(Narrow::U64)
    }

    /// The number that these bits stand for in an integer type.
    pub fn number(&self, bits: i64) -> i128 {
        if self.is_u64() { i128::from(bits as u64) } else { i128::from(bits) }
    }

    /// What an integer type keeps of a 64-bit result.
    pub fn wrap_int(&self, v: i64) -> i64 {
        match self {
            Type::U8 => v & 255,
            Type::Narrow(n) => n.wrap(v),
            _ => v,
        }
    }

    /// Bytes of a number that is packed in memory. Every other scalar takes a
    /// word of eight bytes, a `bool` too.
    pub fn packed_bytes(&self) -> Option<usize> {
        match self {
            Type::U8 => Some(1),
            Type::Narrow(n) => Some(n.bytes()),
            Type::F32 => Some(4),
            _ => None,
        }
    }

    /// Memory element stride in bytes when stored in a contiguous buffer (`*T` or `T[]`).
    pub fn elem_size_bytes(&self) -> usize {
        self.packed_bytes().unwrap_or(8)
    }
}

impl fmt::Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Type::Int => write!(f, "int"),
            Type::U8 => write!(f, "u8"),
            Type::Float => write!(f, "float"),
            Type::Bool => write!(f, "bool"),
            Type::Str => write!(f, "str"),
            Type::Ptr => write!(f, "ptr"),
            Type::Void => write!(f, "void"),
            Type::Narrow(n) => write!(f, "{}", n.name()),
            Type::F32 => write!(f, "f32"),
            Type::Pointer(inner) => write!(f, "*{}", inner),
            Type::Slice(inner) => write!(f, "{}[]", inner),
            Type::Struct(Some(m), name) => write!(f, "{}.{}", m, name),
            Type::Struct(None, name) => write!(f, "{}", name),
            Type::Generic(m, name, args) => {
                if let Some(mod_name) = m {
                    write!(f, "{}.", mod_name)?;
                }
                write!(f, "{}<", name)?;
                for (i, a) in args.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{}", a)?;
                }
                write!(f, ">")
            }
            // The key of a generic enum knows its arguments: `m2::Option__int`.
            Type::Enum(key, name) => match key.rsplit("::").next() {
                Some(symbol) if symbol.len() > name.len() => write!(f, "{symbol}"),
                _ => write!(f, "{name}"),
            },
            Type::Null => write!(f, "null"),
            Type::Fn { params, ret } | Type::Closure { params, ret } => {
                f.write_str(if matches!(self, Type::Fn { .. }) { "fn(" } else { "closure(" })?;
                for (i, p) in params.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{}", p)?;
                }
                if *ret.as_ref() == Type::Void {
                    write!(f, ") -> void")
                } else {
                    write!(f, ") -> {}", ret)
                }
            }
        }
    }
}

#[derive(Debug, Clone, Default)]
pub struct ModuleAst {
    pub imports: Vec<ImportDecl>,
    pub consts: Vec<ConstDecl>,
    pub enums: Vec<EnumDecl>,
    pub interfaces: Vec<InterfaceDecl>,
    pub structs: Vec<StructDecl>,
    pub impls: Vec<ImplDecl>,
    pub externs: Vec<ExternFnDecl>,
    pub functions: Vec<FunctionDecl>,
    pub tests: Vec<TestDecl>,
}

#[derive(Debug, Clone)]
pub struct ImportDecl {
    pub target: String,
    pub is_string_path: bool,
    pub alias: Option<String>,
    pub symbols: Vec<(String, Span)>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ConstDecl {
    /// `let` outside of functions: a variable of the module.
    pub is_var: bool,
    /// The first value is computed when the program starts, see `sema::globals`.
    pub at_start: bool,
    pub name: String,
    pub ty: Option<Type>,
    pub value: Expr,
    pub span: Span,
}

/// The type that has the interface, inside of the interface.
pub const SELF_TYPE: &str = "Self";

/// `interface Shape { fn area(self) -> float; }`. The bodies are empty.
#[derive(Debug, Clone)]
pub struct InterfaceDecl {
    pub name: String,
    pub methods: Vec<FunctionDecl>,
    pub span: Span,
    /// No value can have the interface as its type: some method uses `Self`.
    pub bound_only: bool,
}

/// `shapes.Shape` in `impl shapes.Shape for Circle` and in `<T: shapes.Shape>`.
#[derive(Debug, Clone)]
pub struct InterfaceRef {
    pub module: Option<String>,
    pub name: String,
    pub span: Span,
}

/// `T: Shape` in a list of type parameters.
#[derive(Debug, Clone)]
pub struct Bound {
    pub param: String,
    pub interface: InterfaceRef,
}

#[derive(Debug, Clone)]
pub struct EnumVariant {
    pub name: String,
    pub value: Option<i64>,
    pub payload: Option<Type>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct EnumDecl {
    pub name: String,
    pub display_name: Option<String>,
    pub type_params: Vec<String>,
    pub bounds: Vec<Bound>,
    /// The values of an interface: one variant for each type that has it.
    pub is_interface: bool,
    pub variants: Vec<EnumVariant>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct StructField {
    pub name: String,
    pub ty: Type,
    pub is_owned: bool,
    /// `*T` of a generic struct: a buffer of elements, which are up to the
    /// code of the struct, and not an object of type `T`.
    pub is_buffer: bool,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct StructDecl {
    pub name: String,
    pub type_params: Vec<String>,
    pub bounds: Vec<Bound>,
    pub fields: Vec<StructField>,
    /// `extern struct`: the fields lie in memory as in C.
    pub is_extern: bool,
    pub span: Span,
    /// The place of the program that made this instance of a generic struct:
    /// a module and a position in it.
    pub used_at: Option<(usize, Span)>,
}

#[derive(Debug, Clone)]
pub struct ImplDecl {
    /// `impl Shape for Circle`.
    pub interface: Option<InterfaceRef>,
    pub type_params: Vec<String>,
    pub struct_name: String,
    pub struct_type_args: Vec<Type>,
    pub methods: Vec<FunctionDecl>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct Param {
    pub name: String,
    pub ty: Type,
    pub is_owned: bool,
    /// The value of an argument that a call leaves out.
    pub default: Option<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ContractClause {
    pub expr: Expr,
    pub raw_text: String,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct ExternFnDecl {
    pub name: String,
    pub link_name: Option<String>,
    pub params: Vec<Param>,
    /// Declared with a trailing `...`.
    pub variadic: bool,
    pub return_type: Type,
    pub requires: Vec<ContractClause>,
    pub ensures: Vec<ContractClause>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct FunctionDecl {
    /// `strict fn`: nothing in it may be left to a runtime check.
    pub strict: bool,
    pub name: String,
    pub type_params: Vec<String>,
    pub bounds: Vec<Bound>,
    pub params: Vec<Param>,
    pub return_type: Type,
    pub requires: Vec<ContractClause>,
    pub ensures: Vec<ContractClause>,
    pub body: Block,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct TestDecl {
    pub name: String,
    pub body: Block,
    pub span: Span,
}

/// Names of functions written as values, followed by the line.
pub const FN_VALUE: &str = "__qed_fn_";

#[derive(Debug, Clone)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct MatchArm {
    pub pattern: MatchPattern,
    pub body: Block,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum MatchPattern {
    Wildcard,
    /// `a | b | 1..=9`: one of these.
    Any(Vec<PatternPart>),
}

/// A value, or a range if there is an end.
#[derive(Debug, Clone)]
pub struct PatternPart {
    pub value: Expr,
    pub end: Option<Expr>,
    /// `..=`: the end belongs to the range.
    pub inclusive: bool,
    /// The patterns inside of this one.
    pub inner: Option<Inner>,
}

#[derive(Debug, Clone)]
pub enum Inner {
    /// `(1, _)`. The value of the part means nothing.
    Tuple(Vec<MatchPattern>),
    /// `Some((a, b))`. The value of the part names the variant.
    Payload(Box<MatchPattern>),
}

impl MatchPattern {
    /// Every expression in the pattern.
    pub fn exprs_mut(&mut self) -> Vec<&mut Expr> {
        let mut out = Vec::new();
        self.collect_exprs(&mut out);
        out
    }

    fn collect_exprs<'p>(&'p mut self, out: &mut Vec<&'p mut Expr>) {
        let Self::Any(parts) = self else { return };
        for PatternPart { value, end, inner, .. } in parts {
            out.push(value);
            out.extend(end);
            match inner {
                Some(Inner::Tuple(parts)) => parts.iter_mut().for_each(|p| p.collect_exprs(out)),
                Some(Inner::Payload(payload)) => payload.collect_exprs(out),
                None => {}
            }
        }
    }

    /// Is it about a tuple or about a variant with a payload?
    pub fn takes_apart(&self) -> bool {
        let of_payload = |p: &PatternPart| matches!(p.value.kind, ExprKind::Call { .. } | ExprKind::MethodCall { .. });
        matches!(self, Self::Any(parts) if parts.iter().any(|p| p.inner.is_some() || of_payload(p)))
    }

    /// Does it look into tuples or payloads?
    pub fn is_deep(&self) -> bool {
        matches!(self, Self::Any(parts) if parts.iter().any(|p| p.inner.is_some()))
    }
}

#[derive(Debug, Clone)]
pub enum Stmt {
    Let {
        name: String,
        ty: Option<Type>,
        init: Expr,
        span: Span,
    },
    Assign {
        target: AssignTarget,
        op: AssignOp,
        value: Expr,
        span: Span,
    },
    Expr {
        expr: Expr,
        span: Span,
    },
    Prove {
        cond: Expr,
        raw_text: String,
        message: Option<String>,
        span: Span,
        /// The check of a range: what the program says when it fails.
        failure: Option<String>,
    },
    If {
        cond: Expr,
        then_block: Block,
        else_branch: Option<ElseBranch>,
        span: Span,
    },
    Match {
        scrutinee: Expr,
        arms: Vec<MatchArm>,
        span: Span,
    },
    While {
        cond: Expr,
        invariants: Vec<ContractClause>,
        body: Block,
        span: Span,
    },
    For {
        init: Option<Box<Stmt>>,
        cond: Option<Expr>,
        step: Option<Box<Stmt>>,
        invariants: Vec<ContractClause>,
        body: Block,
        span: Span,
    },
    ForRange {
        var: String,
        start: Expr,
        end: Expr,
        invariants: Vec<ContractClause>,
        body: Block,
        span: Span,
    },
    ForIn {
        /// `i` in `for i, x in arr`, the key in `for k, v in map`.
        index: Option<String>,
        var: String,
        iter: Expr,
        invariants: Vec<ContractClause>,
        body: Block,
        span: Span,
    },
    Return {
        value: Option<Expr>,
        span: Span,
    },
    Break {
        span: Span,
    },
    Continue {
        span: Span,
    },
    Defer {
        stmt: Box<Stmt>,
        span: Span,
    },
    Arena {
        name: Option<String>,
        body: Block,
        span: Span,
    },
    Block(Block),
    /// The value of a branch, see `ExprKind::Value`.
    Yield {
        value: Expr,
        span: Span,
    },
}

#[derive(Debug, Clone)]
pub enum AssignTarget {
    Var(String),
    Index { base: Expr, index: Expr },
    Field { base: Expr, field: String },
}

#[derive(Debug, Clone)]
pub enum ElseBranch {
    ElseIf(Box<Stmt>),
    Else(Block),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AssignOp {
    Assign,
    AddAssign,
    SubAssign,
    MulAssign,
    DivAssign,
    ModAssign,
    BitAndAssign,
    BitOrAssign,
    BitXorAssign,
    ShlAssign,
    ShrAssign,
}

#[derive(Debug, Clone)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

impl Expr {
    pub fn is_tuple_literal(&self) -> bool {
        matches!(&self.kind, ExprKind::NewStruct { name, is_heap: false, .. } if name.starts_with(TUPLE))
    }

    /// `end + 1` for the end of `..=`.
    pub fn plus_one(self) -> Self {
        let span = self.span;
        let one = Box::new(Expr { kind: ExprKind::IntLit(1), span });
        Expr { kind: ExprKind::Binary { op: BinOp::Add, lhs: Box::new(self), rhs: one }, span }
    }
}

#[derive(Debug, Clone)]
pub enum ExprKind {
    IntLit(i64),
    FloatLit(f64),
    BoolLit(bool),
    StrLit(String),
    NullLit,
    Var(String),
    Unary {
        op: UnaryOp,
        expr: Box<Expr>,
    },
    Binary {
        op: BinOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    Cast {
        expr: Box<Expr>,
        target_ty: Type,
    },
    Call {
        module: Option<String>,
        name: String,
        type_args: Vec<Type>,
        args: Vec<Expr>,
    },
    MethodCall {
        base: Box<Expr>,
        name: String,
        type_args: Vec<Type>,
        args: Vec<Expr>,
    },
    FormatStr {
        parts: Vec<FmtPart>,
    },
    FieldAccess {
        base: Box<Expr>,
        field: String,
    },
    Index {
        base: Box<Expr>,
        index: Box<Expr>,
    },
    NewArray {
        elem_ty: Type,
        len: Box<Expr>,
    },
    /// `make T[n]`. `make T[h][w]` makes `h` rows of `w` elements each.
    MakeSlice {
        elem_ty: Type,
        lens: Vec<Expr>,
    },
    ArrayLit {
        elems: Vec<Expr>,
    },
    NewStruct {
        module: Option<String>,
        name: String,
        type_args: Vec<Type>,
        fields: Vec<(String, Expr, Span)>,
        is_heap: bool,
    },
    Move(Box<Expr>),
    /// `e?`: the payload of `Ok` or `Some`, or a return with the other one.
    Try(Box<Expr>),
    /// `a[start..end]`: a copy of these elements or bytes.
    Range {
        base: Box<Expr>,
        start: Option<Box<Expr>>,
        end: Option<Box<Expr>>,
    },
    /// A function without a name. The expansion of generics gives it one and
    /// moves it to the module, see `sema/closures.rs`. Until then its `name`
    /// is the type of the closure, if it uses variables around it.
    Function { function: Box<FunctionDecl>, is_move: bool },
    /// `if` or `match` whose branches end with `Stmt::Yield`.
    Value(Box<Stmt>),
    CallValue {
        callee: Box<Expr>,
        args: Vec<Expr>,
    },
}

#[derive(Debug, Clone)]
pub enum FmtPart {
    Lit(String),
    Expr(Expr, FmtSpec),
}

/// Layout of one interpolation: `{x:[<|>][0][width][.precision]}`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct FmtSpec {
    /// `Some(true)` aligns to the right, `None` depends on the type.
    pub right: Option<bool>,
    pub zeros: bool,
    pub width: u16,
    pub precision: Option<u8>,
    pub style: FmtStyle,
}

/// The last letter of a layout.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum FmtStyle {
    #[default]
    Plain,
    /// `x`
    Hex,
    /// `X`
    UpperHex,
    /// `b`
    Binary,
    /// `?`: the way a value looks inside of another one, text in quotes.
    Quoted,
    /// `,`: the elements of a slice without brackets and quotes.
    Joined,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum UnaryOp {
    Neg,
    Not,
    BitNot,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Eq,
    Neq,
    Lt,
    Lte,
    Gt,
    Gte,
    And,
    Or,
    /// The operations of `u64` that differ from those of `int`. A program does
    /// not write them, see `sema/unsigned.rs`.
    UDiv,
    UMod,
    UShr,
    ULt,
    ULte,
    UGt,
    UGte,
}

impl BinOp {
    /// Division and remainder, which stop the program for the divisor zero.
    pub fn divides(self) -> bool {
        matches!(self, Self::Div | Self::Mod | Self::UDiv | Self::UMod)
    }

    pub fn compares(self) -> bool {
        matches!(self, Self::Eq | Self::Neq | Self::Lt | Self::Lte | Self::Gt | Self::Gte)
            || matches!(self, Self::ULt | Self::ULte | Self::UGt | Self::UGte)
    }

    /// The same operation on numbers without a sign.
    pub fn unsigned(self) -> Self {
        match self {
            Self::Div => Self::UDiv,
            Self::Mod => Self::UMod,
            Self::Shr => Self::UShr,
            Self::Lt => Self::ULt,
            Self::Lte => Self::ULte,
            Self::Gt => Self::UGt,
            Self::Gte => Self::UGte,
            other => other,
        }
    }
}
