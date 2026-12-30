//! Facts about calls and stack frames shared by the assembly backends.
use std::collections::HashMap;

use crate::sema::effects::has_effects;
use crate::sema::ir::{
    CheckedProgram, StateTransition, StructLayout, TContract, TExpr, TExprKind, TFuncRef, TFunction, TStmt,
};
use crate::syntax::ast::{Narrow, Type};

/// How the result register of a call becomes a QED value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum ReturnFix {
    Full,
    /// C `int`: sign-extend 32 bits.
    Int32,
    /// C leaves the bits above a narrow result undefined.
    Byte,
    Bool,
    Narrow(Narrow),
}

/// The type that says how a struct field lies in memory: a `u8` or a `bool`
/// takes a whole word there.
pub(super) fn field_store(ty: &Type) -> &Type {
    if *ty == Type::U8 { &Type::Int } else { ty }
}

/// True if a field is a word for a general register.
pub(super) fn is_word_field(ty: &Type) -> bool {
    ty.is_u64() || !matches!(ty, Type::Float | Type::F32 | Type::Narrow(_))
}

/// What a call site needs to know about a function.
pub(super) struct CallSig {
    pub ret: ReturnFix,
    /// Number of named parameters when the rest go through `...`.
    pub variadic: Option<usize>,
    params: Vec<Type>,
}

impl CallSig {
    fn new(f: &TFuncRef) -> Self {
        let ret = match f.return_type {
            _ if f.ret_is_i32 => ReturnFix::Int32,
            Type::U8 if f.is_extern => ReturnFix::Byte,
            Type::Bool if f.is_extern => ReturnFix::Bool,
            Type::Narrow(n) if f.is_extern => ReturnFix::Narrow(n),
            _ => ReturnFix::Full,
        };
        Self { ret, variadic: f.variadic.then_some(f.param_types.len()), params: f.param_types.clone() }
    }

    /// A struct argument is passed as the address of the caller's storage and
    /// copied by the callee, too late if another argument changes it first.
    fn copies_argument(&self, args: &[TExpr], i: usize, layouts: &HashMap<String, StructLayout>) -> bool {
        self.params.get(i).is_some_and(|p| p.is_value_aggregate(layouts))
            && !matches!(args[i].kind, TExprKind::NewStruct { .. } | TExprKind::Call { .. } | TExprKind::CallIndirect { .. })
            && args[i + 1..].iter().any(has_effects)
    }
}

pub(super) fn call_sigs(program: &CheckedProgram) -> HashMap<String, CallSig> {
    program.func_registry.iter().map(|(key, f)| (key.clone(), CallSig::new(f))).collect()
}

/// Assigns deterministic frame scratch (offset, size within the per-frame scratch
/// region) to every value-struct literal, value-struct result, and struct argument
/// that a later argument of the same call may change.
pub(super) fn collect_struct_scratch(
    func: &TFunction,
    layouts: &HashMap<String, StructLayout>,
    sigs: &HashMap<String, CallSig>,
    start_cursor: usize,
) -> (HashMap<usize, (usize, usize)>, usize) {
    let mut scratch = Scratch { layouts, sigs, map: HashMap::new(), cursor: start_cursor };
    scratch.stmts(&func.body);
    (scratch.map, scratch.cursor.next_multiple_of(16))
}

struct Scratch<'a> {
    layouts: &'a HashMap<String, StructLayout>,
    sigs: &'a HashMap<String, CallSig>,
    /// Keyed by the address of the expression, which is stable during emission.
    map: HashMap<usize, (usize, usize)>,
    cursor: usize,
}

impl Scratch<'_> {
    fn reserve(&mut self, e: &TExpr) {
        let size = e.ty.slot_bytes_with(self.layouts);
        self.map.insert(e as *const TExpr as usize, (self.cursor, size));
        self.cursor += size;
    }

    fn exprs(&mut self, list: &[TExpr]) {
        for e in list {
            self.expr(e);
        }
    }

    fn stmts(&mut self, list: &[TStmt]) {
        for s in list {
            self.stmt(s);
        }
    }

    fn expr(&mut self, e: &TExpr) {
        if matches!(e.kind, TExprKind::NewStruct { .. } | TExprKind::Call { .. } | TExprKind::CallIndirect { .. })
            && e.ty.is_value_aggregate(self.layouts)
        {
            self.reserve(e);
        }
        match &e.kind {
            TExprKind::Unary { expr: inner, .. }
            | TExprKind::Cast { expr: inner, .. }
            | TExprKind::BuiltinFree { ptr_expr: inner, .. }
            | TExprKind::SliceLen { slice: inner }
            | TExprKind::SlicePtr { slice: inner }
            | TExprKind::StrLen { expr: inner }
            | TExprKind::NewArray { len: inner, .. }
            | TExprKind::MakeSlice { len: inner, .. }
            | TExprKind::FieldLoad { base: inner, .. } => self.expr(inner),
            TExprKind::Binary { lhs: a, rhs: b, .. } | TExprKind::IndexLoad { base: a, index: b, .. } => {
                self.expr(a);
                self.expr(b);
            }
            TExprKind::Call { callee_key, args, runtime_requires, .. } => {
                for (i, a) in args.iter().enumerate() {
                    if self.sigs.get(callee_key).is_some_and(|sig| sig.copies_argument(args, i, self.layouts)) {
                        self.reserve(a);
                    }
                    self.expr(a);
                }
                for (cond, _) in runtime_requires {
                    self.expr(cond);
                }
            }
            TExprKind::CallIndirect { callee, args } => {
                self.expr(callee);
                self.exprs(args);
            }
            TExprKind::BuiltinPrint { args: list, .. }
            | TExprKind::StrBuild { parts: list, .. }
            | TExprKind::ArrayLit { elems: list, .. } => self.exprs(list),
            TExprKind::NewStruct { field_inits, .. } => {
                for (_, _, value) in field_inits {
                    self.expr(value);
                }
            }
            TExprKind::IntLit(_)
            | TExprKind::EncodedInt(_)
            | TExprKind::FloatLit(_)
            | TExprKind::BoolLit(_)
            | TExprKind::StrLit(_)
            | TExprKind::EncryptedStr { .. }
            | TExprKind::NullLit
            | TExprKind::LoadLocal(_)
            | TExprKind::Move { .. }
            | TExprKind::FuncRef { .. } => {}
        }
    }

    fn stmt(&mut self, s: &TStmt) {
        match s {
            TStmt::StoreLocal { value: e, .. }
            | TStmt::Expr(e)
            | TStmt::Prove { cond: e, .. }
            | TStmt::Assert { cond: e, .. } => self.expr(e),
            TStmt::StoreIndex { base, index, value, .. } => {
                self.expr(base);
                self.expr(index);
                self.expr(value);
            }
            TStmt::StoreField { base, value, .. } => {
                self.expr(base);
                self.expr(value);
            }
            TStmt::If { cond, then_body, else_body, .. } => {
                self.expr(cond);
                self.stmts(then_body);
                self.stmts(else_body.as_deref().unwrap_or(&[]));
            }
            TStmt::While { cond, invariants, body, .. } => {
                self.expr(cond);
                self.contracts(invariants);
                self.stmts(body);
            }
            TStmt::For { init, cond, step, invariants, body, .. } => {
                init.iter().chain(step).for_each(|s| self.stmt(s));
                cond.iter().for_each(|c| self.expr(c));
                self.contracts(invariants);
                self.stmts(body);
            }
            TStmt::Return { value, runtime_ensures, .. } => {
                value.iter().for_each(|v| self.expr(v));
                self.contracts(runtime_ensures);
            }
            TStmt::Block(body) | TStmt::Arena { body, .. } => self.stmts(body),
            TStmt::Defer { stmt, .. } => self.stmt(stmt),
            TStmt::StateMachine { blocks, .. } => {
                for b in blocks {
                    self.stmts(&b.stmts);
                    if let StateTransition::Branch { cond, .. } = &b.transition {
                        self.expr(cond);
                    }
                }
            }
            _ => {}
        }
    }

    fn contracts(&mut self, list: &[TContract]) {
        for c in list {
            self.expr(&c.expr);
        }
    }
}
