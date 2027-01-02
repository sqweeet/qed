//! Which values of a function may lead to memory behind some of its
//! parameters, and what the function does with that memory. Every expression
//! is judged by its parts, without regard to the order of statements.

use std::collections::{HashMap, HashSet};

use crate::diagnostics::Span;
use crate::prover::walk::{each_expr, each_stmt, own_exprs, parts};
use crate::sema::ir::{TExpr, TExprKind, TFunction, TStmt};
use crate::syntax::array::array_len;
use crate::syntax::ast::Type;

use super::{module, Threads};

/// C functions that only read what these arguments lead to.
const READERS: &[(&str, &[usize])] = &[
    ("_memcpy", &[1]), ("_memmove", &[1]), ("_memcmp", &[0, 1]), ("_memchr", &[0]), ("_strlen", &[0]),
    ("_strcmp", &[0, 1]), ("_strncmp", &[0, 1]), ("_fwrite", &[0]), ("_qed_fmt_parse", &[0]),
    ("_qed_os_run", &[0]), ("_qed_http_request", &[3]),
];

/// C functions whose result is always memory of its own, never a part of what
/// they were given. A `FILE*` does not lead to its path.
const MAKERS: &[&str] = &["_fopen", "_qed_fs_read", "_qed_fs_dir_open", "_qed_os_get_env", "_qed_os_run"];

/// Something that is not a mere read, and where.
#[derive(Clone)]
pub(super) struct Change<'a> {
    pub func: &'a TFunction,
    pub span: Span,
    pub what: &'static str,
}

/// What a function does with the parameters in question.
#[derive(Clone, Default)]
pub(super) struct Use<'a> {
    pub change: Option<Change<'a>>,
    /// The result may lead there.
    pub result: Option<Span>,
}

pub(super) struct Borrows<'t, 'a> {
    threads: &'t Threads<'a>,
    /// Done, or None while it is being looked at.
    known: HashMap<(&'a str, Vec<bool>), Option<Use<'a>>>,
}

/// One function while its slots are being marked.
struct Marks {
    slots: HashSet<usize>,
}

impl<'t, 'a> Borrows<'t, 'a> {
    pub fn new(threads: &'t Threads<'a>) -> Self {
        Self { threads, known: HashMap::new() }
    }

    /// May a value of this type lead to memory?
    fn leads(&self, ty: &Type) -> bool {
        match ty {
            Type::Str | Type::Ptr | Type::Pointer(_) | Type::Slice(_) | Type::Null => true,
            Type::Struct(Some(home), name) => self.inside(&format!("{home}::{name}")),
            Type::Struct(None, _) | Type::Generic(..) | Type::Closure { .. } => true,
            Type::Enum(key, _) => self.inside(key),
            // Every type by name, so that a new one has to be thought about.
            Type::Int | Type::U8 | Type::Float | Type::Bool | Type::Void | Type::Narrow(_) | Type::F32 | Type::Fn { .. } => false,
        }
    }

    fn inside(&self, key: &str) -> bool {
        self.threads.program.struct_layouts.get(key).is_some_and(|l| {
            let payloads = l.enum_variants.iter().filter_map(|(_, payload)| payload.as_ref());
            // By-value types cannot contain themselves.
            l.fields.iter().map(|(_, ty, _)| ty).chain(payloads).any(|ty| self.leads(ty))
        })
    }

    /// `marked`: the parameters whose memory is not the function's own.
    pub fn uses(&mut self, func: &'a TFunction, marked: &[bool]) -> Use<'a> {
        let key = (func.key.as_str(), marked.to_vec());
        match self.known.get(&key) {
            Some(Some(known)) => return known.clone(),
            // A recursive call: its changes are found further up.
            Some(None) => {
                let result = self.leads(&func.return_type).then_some(func.span);
                return Use { change: None, result };
            }
            None => {}
        }
        self.known.insert(key.clone(), None);
        let params = func.params.iter().zip(marked).filter(|((_, _, ty), marked)| **marked && self.leads(ty));
        let mut marks = Marks { slots: params.map(|((_, slot, _), _)| *slot).collect() };
        let mut out = Use::default();
        if !marks.slots.is_empty() {
            self.mark(func, &mut marks);
            self.judge(func, &marks, &mut out);
        }
        self.known.insert(key, Some(out.clone()));
        out
    }

    fn mark(&mut self, func: &'a TFunction, marks: &mut Marks) {
        loop {
            let before = marks.slots.len();
            each_stmt(&func.body, &mut |stmt| match stmt {
                TStmt::StoreLocal { slot, value, .. } if self.marked(value, marks) => {
                    marks.slots.insert(*slot);
                }
                TStmt::StoreField { base, value, .. } if self.marked(value, marks) => {
                    marks.slots.extend(own_part(base));
                }
                _ => {}
            });
            if marks.slots.len() == before {
                return;
            }
        }
    }

    /// May the value of the expression lead to the memory in question?
    fn marked(&mut self, e: &'a TExpr, marks: &Marks) -> bool {
        if !self.leads(&e.ty) {
            return false;
        }
        // `move job.list` leaves nothing behind. In a parallel loop it is a
        // change of what the threads share, see `change`.
        if e.taken_place().is_some() {
            return false;
        }
        match &e.kind {
            TExprKind::LoadLocal(slot) | TExprKind::Move { slot } => marks.slots.contains(slot),
            TExprKind::StrBuild { .. } | TExprKind::NewArray { .. } | TExprKind::MakeSlice { .. } => false,
            // The text is new; pointer arithmetic is not.
            TExprKind::Binary { .. } if e.ty == Type::Str => false,
            TExprKind::Call { callee_key, args, .. } => {
                let given = self.given(args, marks);
                if !given.contains(&true) || module(callee_key) == self.threads.home && !callee_key.ends_with("lent") {
                    return false;
                }
                let target = self.threads.program.func_registry.get(callee_key);
                if target.is_some_and(|f| f.is_extern && MAKERS.contains(&f.target_sym.as_str())) {
                    return false;
                }
                match self.threads.functions.get(callee_key.as_str()).copied() {
                    Some(callee) => self.uses(callee, &given).result.is_some(),
                    None => true,
                }
            }
            TExprKind::CallIndirect { callee, args } => {
                let given = self.given(args, marks);
                let targets = self.threads.targets(&callee.ty).to_vec();
                given.contains(&true)
                    && (self.threads.foreign.contains(&callee.ty)
                        || targets.into_iter().any(|f| self.uses(f, &given).result.is_some()))
            }
            // An owner, as an `own` field, gets its own copy of a string.
            TExprKind::ArrayLit { elem_ty: Type::Str, arena_slot: None, .. } => false,
            TExprKind::NewStruct { field_inits, .. } => {
                let owned = |at: &usize| match e.ty.pointee() {
                    Type::Enum(..) => true,
                    object => self.layout(object).is_some_and(|l| l.owned_fields.iter().any(|(o, _)| o == at)),
                };
                let kept: Vec<_> = field_inits.iter().filter(|(at, _, value)| value.ty != Type::Str || !owned(at)).collect();
                kept.into_iter().any(|(_, _, value)| self.marked(value, marks))
            }
            _ => {
                let mut found = false;
                parts(e, &mut |part| found = found || self.marked(part, marks));
                found
            }
        }
    }

    /// Is this place itself, or the object it points to, part of the memory in
    /// question? A struct by value may hold only numbers and still lie there.
    fn place_marked(&mut self, e: &'a TExpr, marks: &Marks) -> bool {
        let mut place = e;
        while place.ty.is_value_struct() {
            match &place.kind {
                TExprKind::FieldLoad { base, .. } | TExprKind::IndexLoad { base, .. } => place = base,
                _ => break,
            }
        }
        self.marked(place, marks) || self.marked(e, marks)
    }

    /// Which arguments lead to the memory in question. A method gets the
    /// address of a struct that is stored by value.
    fn given(&mut self, args: &'a [TExpr], marks: &Marks) -> Vec<bool> {
        args.iter().map(|a| self.place_marked(a, marks)).collect()
    }

    fn judge(&mut self, func: &'a TFunction, marks: &Marks, out: &mut Use<'a>) {
        each_stmt(&func.body, &mut |stmt| {
            let mut note = |span, what| {
                out.change.get_or_insert(Change { func, span, what });
            };
            match stmt {
                TStmt::StoreIndex { base, value, elem_ty, span, .. } => {
                    if self.marked(base, marks) {
                        note(*span, "changes");
                    } else if *elem_ty != Type::Str && self.marked(value, marks) {
                        note(*span, "stores a part of");
                    }
                }
                TStmt::StoreField { base, value, field_ty, span, .. } if own_part(base).is_none() => {
                    if self.place_marked(base, marks) {
                        note(*span, "changes");
                    } else if *field_ty != Type::Str && self.marked(value, marks) {
                        note(*span, "stores a part of");
                    }
                }
                TStmt::Return { value: Some(value), span, .. } if self.marked(value, marks) => {
                    out.result.get_or_insert(*span);
                }
                _ => {}
            }
            own_exprs(stmt, &mut |e| each_expr(e, &mut |e| {
                if let Some(change) = self.change(func, e, marks) {
                    out.change.get_or_insert(change);
                }
            }));
        });
    }

    /// What this expression itself does, without its parts.
    fn change(&mut self, func: &'a TFunction, e: &'a TExpr, marks: &Marks) -> Option<Change<'a>> {
        let here = |what| Some(Change { func, span: e.span, what });
        if let Some(place) = e.taken_place() {
            let (TExprKind::FieldLoad { base, .. } | TExprKind::IndexLoad { base, .. }) = &place.kind else {
                return None;
            };
            return if self.place_marked(base, marks) { here("takes a part of") } else { None };
        }
        match &e.kind {
            TExprKind::BuiltinFree { ptr_expr, .. } if self.marked(ptr_expr, marks) => here("frees a part of"),
            TExprKind::NewStruct { field_inits, .. } => {
                let layout = self.built(&e.ty);
                let owned = |at: &usize| layout.is_none_or(|l| l.owned_fields.iter().any(|(o, _)| o == at));
                let mut inits = field_inits.iter().filter(|(at, _, value)| owned(at) && value.ty != Type::Str);
                if inits.any(|(_, _, value)| self.marked(value, marks)) { here("gives away a part of") } else { None }
            }
            TExprKind::Call { callee_key, args, .. } => {
                let given = self.given(args, marks);
                if !given.contains(&true) {
                    return None;
                }
                let callee = self.threads.program.func_registry.get(callee_key)?;
                if callee.is_extern {
                    let reads = READERS.iter().find(|(name, _)| *name == callee.target_sym).map_or(&[][..], |r| r.1);
                    let mut changed = given.iter().zip(args).enumerate();
                    let changed = changed.any(|(i, (given, arg))| *given && arg.ty != Type::Str && !reads.contains(&i));
                    return if changed { here("gives C code access to") } else { None };
                }
                let mut owned = given.iter().zip(args).zip(&callee.param_owned);
                if owned.any(|((given, arg), owned)| *given && *owned && arg.ty != Type::Str) {
                    return here("gives away a part of");
                }
                // The methods of a handle are made for this.
                if module(callee_key) == self.threads.home {
                    return None;
                }
                let is_array = callee_key
                    .split("::__impl_").nth(1).is_some_and(|name| array_len(name).is_some());
                let callee = self.threads.functions.get(callee_key.as_str()).copied()?;
                let change = self.uses(callee, &given).change?;
                // `h.data[i] = x`: the program did not write the function.
                if is_array { here("changes") } else { Some(change) }
            }
            TExprKind::CallIndirect { callee, args } => {
                let given = self.given(args, marks);
                if !given.contains(&true) {
                    return None;
                }
                let targets = self.threads.targets(&callee.ty).to_vec();
                if targets.is_empty() {
                    return here("gives a function value access to");
                }
                let mut objects = given.iter().zip(args).filter(|(given, arg)| **given && arg.ty != Type::Str);
                if self.threads.foreign.contains(&callee.ty) && objects.next().is_some() {
                    return here("gives C code access to");
                }
                targets.into_iter().find_map(|f| self.uses(f, &given).change)
            }
            _ => None,
        }
    }

    /// The layout of what a struct literal of this type makes.
    fn built(&self, ty: &Type) -> Option<&'a crate::sema::ir::StructLayout> {
        match ty {
            Type::Pointer(object) => self.layout(object),
            object => self.layout(object),
        }
    }

    fn layout(&self, object: &Type) -> Option<&'a crate::sema::ir::StructLayout> {
        let Type::Struct(Some(home), name) = object else { return None };
        self.threads.program.struct_layouts.get(&format!("{home}::{name}"))
    }
}

/// The variable that holds this struct by value: a store into it changes only
/// the variable.
fn own_part(base: &TExpr) -> Option<usize> {
    let mut place = base;
    while place.ty.is_value_struct() {
        match &place.kind {
            TExprKind::LoadLocal(slot) => return Some(*slot),
            TExprKind::FieldLoad { base, .. } => place = base,
            _ => return None,
        }
    }
    None
}
