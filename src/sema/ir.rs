use std::collections::{HashMap, HashSet};
use std::path::PathBuf;
use std::rc::Rc;

use crate::diagnostics::Span;
use crate::sema::closures::closure_name;
use crate::syntax::ast::{BinOp, FmtSpec, Narrow, Type, UnaryOp};

#[derive(Debug, Clone)]
pub struct StructLayout {
    pub canonical_key: String,
    pub display_name: String,
    pub fields: Vec<(String, Type, usize)>,
    pub owned_fields: Vec<(usize, Type)>,
    /// Fields marked `own` whose plain struct or `ptr` owns nothing. They hold
    /// borrows like any other field, but `move` empties them.
    pub plain_fields: Vec<usize>,
    /// Those of them that are buffers of structs which own memory. Freeing the
    /// buffer does not free what its elements own.
    pub buffers: Vec<usize>,
    pub size_bytes: usize,
    /// The alignment of an `extern struct`, whose fields lie in memory as in C.
    pub c_align: Option<usize>,
    /// For the canonical `std/vec.qed` container: `(data_offset, len_offset, elem_type)`.
    /// Its buffer fields own `len` live elements that must be destroyed explicitly.
    pub live_elems: Option<(usize, usize, Type)>,
    /// True if a value of this type owns no memory, so that a copy is as good as
    /// the original.
    pub is_copyable: bool,
    /// Synthetic layout entry for a data-carrying enum (tag at 0, payload at 8).
    pub is_data_enum: bool,
    /// Such an enum that holds the values of an interface.
    pub is_interface: bool,
    /// For synthetic data-enum layouts: `(tag, payload_type)` per variant.
    pub enum_variants: Vec<(i64, Option<Type>)>,
    /// For canonical `std/map.qed` Map: (keys_off, vals_off, states_off, cap_off, key_ty, val_ty).
    pub map_drop: Option<(usize, usize, usize, usize, Type, Type)>,
    /// For the handles of canonical `std/thread.qed`: the field with the function
    /// that ends the object, instead of the usual destructor.
    pub release: Option<usize>,
    /// Only the standard library may write the fields, see `checker/sealed.rs`.
    pub sealed: Option<Sealed>,
}

#[derive(Debug, Clone)]
pub struct Sealed {
    pub kind: Container,
    /// The directory of the modules that may.
    pub library: PathBuf,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Container {
    Vec,
    Map,
    Set,
    Text,
}

#[derive(Debug, Clone)]
pub struct EnumDef {
    pub canonical_key: String,
    pub display_name: String,
    pub variants: Vec<(String, i64)>,
    pub payloads: Vec<Option<Type>>,
    pub is_data: bool,
    /// Holds the values of an interface, see `interface.rs`.
    pub is_interface: bool,
}

impl EnumDef {
    /// Zeroed memory holds none of its variants, although one of them would
    /// say what the payload is.
    pub fn can_be_empty(&self) -> bool {
        self.is_data && self.variants.iter().all(|(_, tag)| *tag != 0)
    }
}

#[derive(Debug, Clone)]
pub enum ConstVal {
    Int(i64),
    U8(u8),
    Narrow(Narrow, i64),
    Float(f64),
    /// Always exact in 32 bits.
    F32(f64),
    Bool(bool),
    Str(String),
    /// The value of an enum without payloads.
    Enum(Type, i64),
    /// The symbol is set once the array has its place in static memory.
    Array { elem: Type, items: Rc<[ConstVal]>, sym: Option<String> },
    /// `let` outside of functions: a field of the object at `sym`.
    Var { sym: String, object: Type, ty: Type, offset: usize },
}

/// Data that the program contains: the header and the elements of a constant
/// slice, or the variables of a module. `TExprKind::FuncRef` is its address.
#[derive(Debug, Clone)]
pub struct Static {
    pub sym: String,
    /// The type of the elements. None: variables, a word for each.
    pub elem: Option<Type>,
    pub values: Vec<StaticValue>,
}

#[derive(Debug, Clone)]
pub enum StaticValue {
    /// A number, a bool, a tag or the bits of a float.
    Word(i64),
    Text(String),
    /// The symbol of another constant slice.
    Slice(String),
}

impl Type {
    pub fn is_value_struct(&self) -> bool {
        matches!(self, Type::Struct(Some(_), _))
    }

    /// A struct that is stored by value and owns memory: it can move, but a copy
    /// only borrows what it holds.
    pub fn is_owning_struct(&self, layouts: &HashMap<String, StructLayout>) -> bool {
        matches!(self, Type::Struct(Some(m), name)
            if layouts.get(&format!("{m}::{name}")).is_some_and(|l| !l.is_copyable))
    }

    /// The elements that die with a slice: a `str[]` owns its strings, a `T[][]`
    /// its rows, and a slice of structs or enums what they own. Other slices only
    /// refer to their elements.
    pub fn owned_elements(&self, layouts: &HashMap<String, StructLayout>) -> Option<&Type> {
        match self {
            Type::Slice(inner) if inner.belongs_to_slice(layouts) => Some(inner),
            _ => None,
        }
    }

    /// True if a slice owns its elements of this type. An enum belongs to it as
    /// a whole if a payload has memory of its own. If it only leads to plain
    /// pointers, a slice of it refers to them, as a slice of pointers does.
    fn belongs_to_slice(&self, layouts: &HashMap<String, StructLayout>) -> bool {
        match self {
            Type::Str | Type::Slice(_) => true,
            _ if closure_name(self).is_some() => true,
            Type::Enum(key, _) => layouts.get(key).is_some_and(|l| {
                // A value of an interface owns its object everywhere.
                l.is_interface && !l.is_copyable
                    || l.enum_variants.iter().any(|(_, payload)| payload.as_ref().is_some_and(|ty| ty.belongs_to_slice(layouts)))
            }),
            _ => self.is_owning_struct(layouts),
        }
    }

    pub fn is_data_enum_with(&self, layouts: &HashMap<String, StructLayout>) -> bool {
        matches!(self, Type::Enum(k, _) if layouts.get(k).map(|l| l.is_data_enum).unwrap_or(false))
    }

    pub fn is_value_aggregate(&self, layouts: &HashMap<String, StructLayout>) -> bool {
        self.is_value_struct() || self.is_data_enum_with(layouts)
    }

    /// The layout of a struct type or of what a pointer to a struct points to.
    pub fn struct_layout<'a>(&self, layouts: &'a HashMap<String, StructLayout>) -> Option<&'a StructLayout> {
        match self {
            Type::Pointer(inner) if matches!(**inner, Type::Struct(..)) => inner.struct_layout(layouts),
            Type::Struct(Some(m), name) => layouts.get(&format!("{m}::{name}")),
            _ => None,
        }
    }

    /// The bytes a value struct takes on the stack: whole words.
    pub fn slot_bytes_with(&self, layouts: &HashMap<String, StructLayout>) -> usize {
        self.size_bytes_with(layouts).next_multiple_of(8)
    }

    pub fn size_bytes_with(&self, layouts: &HashMap<String, StructLayout>) -> usize {
        match self {
            Type::Struct(Some(m), name) => {
                let key = format!("{}::{}", m, name);
                layouts.get(&key).map(|l| l.size_bytes).unwrap_or(8)
            }
            Type::Enum(key, _) => layouts.get(key).map(|l| l.size_bytes).unwrap_or(8),
            _ => self.packed_bytes().unwrap_or(8),
        }
    }
}

impl ConstVal {
    pub fn ty(&self) -> Type {
        match self {
            ConstVal::Int(_) => Type::Int,
            ConstVal::U8(_) => Type::U8,
            ConstVal::Narrow(n, _) => Type::Narrow(*n),
            ConstVal::Float(_) => Type::Float,
            ConstVal::F32(_) => Type::F32,
            ConstVal::Bool(_) => Type::Bool,
            ConstVal::Str(_) => Type::Str,
            ConstVal::Enum(ty, _) | ConstVal::Var { ty, .. } => ty.clone(),
            ConstVal::Array { elem, .. } => Type::Slice(Box::new(elem.clone())),
        }
    }
}

#[derive(Debug, Clone)]
pub struct TContract {
    pub expr: TExpr,
    pub raw_text: String,
    pub span: Span,
    pub runtime_check: bool,
    /// Set only on the range invariant that `for` adds itself: the slot of its
    /// counter. The loop keeps it true unless the body assigns the counter.
    pub counter: Option<usize>,
}

#[derive(Debug, Clone)]
pub struct TFuncRef {
    pub is_extern: bool,
    pub target_sym: String,
    pub display_name: String,
    pub param_types: Vec<Type>,
    pub param_names: Vec<String>,
    pub param_owned: Vec<bool>,
    pub return_type: Type,
    pub ret_is_i32: bool,
    /// C variadic: calls may pass more arguments than `param_types` names.
    pub variadic: bool,
    pub requires: Vec<TContract>,
    pub ensures: Vec<TContract>,
    pub result_slot: Option<usize>,
}

#[derive(Debug, Clone)]
pub struct CheckedProgram {
    pub functions: Vec<TFunction>,
    pub tests: Vec<TFunction>,
    pub struct_layouts: HashMap<String, StructLayout>,
    pub func_registry: HashMap<String, TFuncRef>,
    /// The sorted numbers of every enum without payloads, by canonical key.
    pub enum_tags: HashMap<String, Vec<i64>>,
    pub statics: Vec<Static>,
    /// True when the program resolved the canonical std/net module anywhere.
    pub uses_std_net: bool,
    /// The program declares C functions of its own, outside of `std`.
    pub has_own_c: bool,
    pub raw_arrays: RawArrays,
    /// Functions that only C calls, by symbol, with the parameter types C
    /// declares. `backend::adapters` makes them.
    pub callbacks: HashMap<String, Vec<Type>>,
    pub names: super::names::Names,
}

/// Where a `*T` may lead to an array of structs that own memory, see
/// `buffers.rs`.
#[derive(Debug, Clone, Default)]
pub struct RawArrays {
    /// The modules of `std`, such as `m3`. Their code knows its arrays.
    pub library: HashSet<String>,
    /// What the arrays hold that the program makes, casts to or takes from a
    /// list.
    pub elems: HashSet<Type>,
}

impl RawArrays {
    /// Can a `*T` in this function be an array?
    pub fn may_be(&self, func_key: &str, elem: &Type) -> bool {
        self.elems.contains(elem) || func_key.split_once("::").is_some_and(|(module, _)| self.library.contains(module))
    }
}

#[derive(Debug, Clone)]
pub struct TFunction {
    pub key: String,
    pub name: String,
    pub sym_name: String,
    pub file: String,
    /// Written in the standard library, or only used by it.
    pub is_library: bool,
    pub source: String,
    pub span: Span,
    /// Declared `strict fn`.
    pub strict: bool,
    pub is_entry_main: bool,
    pub main_has_args: bool,
    pub zero_stack: bool,
    pub is_test: bool,
    pub test_title: Option<String>,
    pub params: Vec<(String, usize, Type)>,
    pub param_owned: Vec<bool>,
    pub slot_names: Vec<String>,
    pub slot_types: Vec<Type>,
    pub result_slot: Option<usize>,
    pub return_type: Type,
    pub requires: Vec<TContract>,
    pub ensures: Vec<TContract>,
    pub body: Vec<TStmt>,
}

impl TFunction {
    /// Only inline aggregates need special frame slots or a hidden return pointer.
    /// A payload-free enum has the same representation as an integer.
    pub fn involves_value_aggregate(&self, layouts: &HashMap<String, StructLayout>) -> bool {
        self.return_type.is_value_aggregate(layouts)
            || self.params.iter().any(|(_, _, ty)| ty.is_value_aggregate(layouts))
            || self.slot_types.iter().any(|ty| ty.is_value_aggregate(layouts))
    }
}

#[derive(Debug, Clone)]
pub enum TStmt {
    StoreLocal {
        slot: usize,
        value: TExpr,
        span: Span,
    },
    StoreIndex {
        base: TExpr,
        index: TExpr,
        elem_ty: Type,
        is_slice: bool,
        check_bounds: bool,
        value: TExpr,
        span: Span,
    },
    StoreField {
        base: TExpr,
        offset: usize,
        field_ty: Type,
        value: TExpr,
        span: Span,
    },
    Expr(TExpr),
    Prove {
        cond: TExpr,
        raw_text: String,
        message: Option<String>,
        /// A precondition moved out of an inlined call retains its original
        /// diagnostic. Ordinary prove statements use the source expression.
        /// The message of a check the compiler added itself. Before the
        /// verification this is the last arm of an exhaustive `match`, or the
        /// ends of a range `a[start..end]`.
        runtime_failure: Option<String>,
        /// The check of the last arm of a `match`: it can fail only if all enums
        /// of one of these groups hold numbers that are no variants.
        relies_on: Vec<Vec<Type>>,
        span: Span,
        emit_runtime_check: bool,
    },
    Assert {
        cond: TExpr,
        message: String,
        location: String,
        span: Span,
    },
    If {
        cond: TExpr,
        then_body: Vec<TStmt>,
        else_body: Option<Vec<TStmt>>,
        span: Span,
    },
    While {
        cond: TExpr,
        invariants: Vec<TContract>,
        body: Vec<TStmt>,
        span: Span,
    },
    For {
        init: Option<Box<TStmt>>,
        cond: Option<TExpr>,
        step: Option<Box<TStmt>>,
        invariants: Vec<TContract>,
        body: Vec<TStmt>,
        span: Span,
        /// Source container local slot for `for x in vec { ... }` (mutation guard).
        iter_source: Option<usize>,
    },
    Return {
        value: Option<TExpr>,
        span: Span,
        runtime_ensures: Vec<TContract>,
    },
    Break,
    Continue,
    Defer {
        stmt: Box<TStmt>,
        span: Span,
    },
    Arena {
        arena_slot: usize,
        body: Vec<TStmt>,
        span: Span,
    },
    ArenaDestroy {
        arena_slot: usize,
        zeroize: bool,
    },
    DropPtr {
        slot: usize,
        zero_bytes: Option<usize>,
    },
    DropSlice {
        slot: usize,
        elem_size: usize,
        zeroize: bool,
    },
    Block(Vec<TStmt>),
    StateMachine {
        state_slot: usize,
        entry_id: i64,
        exit_id: i64,
        xor_key: i64,
        blocks: Vec<FlattenedBlock>,
    },
}

#[derive(Debug, Clone)]
pub struct FlattenedBlock {
    pub state_id: i64,
    pub stmts: Vec<TStmt>,
    pub transition: StateTransition,
}

#[derive(Debug, Clone)]
pub enum StateTransition {
    Goto {
        next: i64,
        opaque_fake: Option<(OpaquePredKind, usize, i64)>,
    },
    Branch {
        cond: TExpr,
        then_id: i64,
        else_id: i64,
    },
    Exit,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OpaquePredKind {
    ConsecutiveEven,
    SquareMod4,
    MbaAddIdentity(i64),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConstEncoding {
    XorAdd { encoded: i64, key: i64, salt: i64 },
    AddXor { encoded: i64, key: i64, salt: i64 },
    TripleMba { encoded: i64, k1: i64, k2: i64, k3: i64 },
}

#[derive(Debug, Clone)]
pub struct TExpr {
    pub kind: TExprKind,
    pub ty: Type,
    pub span: Span,
}

impl TExpr {
    /// `move a.b` or `move a[i]`, which leaves the place empty. It has the
    /// shape of an indirect call through null, which no source program can
    /// write. The memory pass replaces it.
    pub fn take_place(place: TExpr, span: Span) -> TExpr {
        let ty = place.ty.clone();
        let callee = Box::new(TExpr { kind: TExprKind::NullLit, ty: Type::Ptr, span });
        TExpr { kind: TExprKind::CallIndirect { callee, args: vec![place] }, ty, span }
    }

    /// The field or the element that a `move` empties.
    pub fn taken_place(&self) -> Option<&TExpr> {
        match &self.kind {
            TExprKind::CallIndirect { callee, args } if matches!(callee.kind, TExprKind::NullLit) => args.first(),
            _ => None,
        }
    }
}

/// Where a text goes. The numbers are known to `qed_rt_print`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Stream {
    Out = 0,
    Err = 1,
    /// stderr, after everything that was printed so far.
    Failure = 2,
}

#[derive(Debug, Clone)]
pub enum TExprKind {
    IntLit(i64),
    EncodedInt(ConstEncoding),
    FloatLit(f64),
    BoolLit(bool),
    StrLit(String),
    EncryptedStr {
        bytes: Vec<u8>,
        key: u8,
        step: u8,
    },
    NullLit,
    LoadLocal(usize),
    Unary {
        op: UnaryOp,
        expr: Box<TExpr>,
    },
    Binary {
        op: BinOp,
        lhs: Box<TExpr>,
        rhs: Box<TExpr>,
        check_div_zero: bool,
    },
    Cast {
        expr: Box<TExpr>,
        from_ty: Type,
        to_ty: Type,
    },
    Call {
        target_sym: String,
        callee_key: String,
        args: Vec<TExpr>,
        ret_is_i32: bool,
        /// `v[i]` of a `Vec` or a text, not a call that the program spells out.
        by_index: bool,
        runtime_requires: Vec<(TExpr, String)>,
    },
    BuiltinPrint {
        newline: bool,
        to: Stream,
        args: Vec<TExpr>,
    },
    BuiltinFree {
        ptr_expr: Box<TExpr>,
        is_slice: bool,
    },
    IndexLoad {
        base: Box<TExpr>,
        index: Box<TExpr>,
        elem_ty: Type,
        is_slice: bool,
        check_bounds: bool,
    },
    FieldLoad {
        base: Box<TExpr>,
        offset: usize,
        field_ty: Type,
    },
    SliceLen {
        slice: Box<TExpr>,
    },
    SlicePtr {
        slice: Box<TExpr>,
    },
    StrLen {
        expr: Box<TExpr>,
    },
    StrBuild {
        parts: Vec<TExpr>,
        /// Layout of each part, or empty when all parts use the default.
        specs: Vec<FmtSpec>,
        arena_slot: Option<usize>,
    },
    NewArray {
        elem_ty: Type,
        len: Box<TExpr>,
        check_non_neg: bool,
        arena_slot: Option<usize>,
    },
    MakeSlice {
        elem_ty: Type,
        len: Box<TExpr>,
        check_non_neg: bool,
        arena_slot: Option<usize>,
    },
    ArrayLit {
        elem_ty: Type,
        elems: Vec<TExpr>,
        arena_slot: Option<usize>,
    },
    NewStruct {
        struct_key: String,
        size_bytes: usize,
        field_inits: Vec<(usize, Type, TExpr)>,
        arena_slot: Option<usize>,
    },
    Move {
        slot: usize,
    },
    /// Address of a named QED function used as a first-class value, or of a
    /// `Static` if the type is a slice or the struct of module variables.
    FuncRef {
        target_sym: String,
    },
    /// Indirect call through a function value expression.
    CallIndirect {
        callee: Box<TExpr>,
        args: Vec<TExpr>,
    },
}
