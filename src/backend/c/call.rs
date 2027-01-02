//! Direct, indirect and foreign calls.
use crate::sema::effects::has_effects;
use crate::sema::externs::{as_c, is_narrow};
use crate::sema::ir::{TExpr, TFuncRef};
use crate::syntax::ast::{Narrow, Type};

use super::names::{c_string, func_name};
use super::units::Item;
use super::value::Val;
use super::CGen;

/// libm functions the C compiler can inline or vectorize when it sees them
/// under their own name with the standard prototype.
const LIBM1: &[&str] = &[
    "sqrt", "fabs", "floor", "ceil", "trunc", "round", "sin", "cos", "tan", "asin", "acos",
    "atan", "exp", "exp2", "log", "log2", "log10", "sinh", "cosh", "tanh", "cbrt", "rint",
];
const LIBM2: &[&str] = &["pow", "fmod", "atan2", "hypot", "fmin", "fmax", "copysign"];

pub(super) fn is_libm(name: &str) -> bool {
    LIBM1.contains(&name) || LIBM2.contains(&name)
}

/// Functions C knows by heart: symbol, result, parameters and definition. It
/// counts literals while compiling and copies short texts in place. `memset`
/// stays a plain call, or wiping a buffer before `free` would disappear.
const KNOWN: &[(&str, &str, &str, &str)] = &[
    ("strlen", "i64", "void *", "(void *s) { return (i64)__builtin_strlen(s); }"),
    ("strcmp", "int", "void *, void *", "(void *a, void *b) { return __builtin_strcmp(a, b); }"),
    ("memcmp", "int", "void *, void *, i64", "(void *a, void *b, i64 n) { return __builtin_memcmp(a, b, n); }"),
    ("memcpy", "void *", "void *, void *, i64", "(void *a, void *b, i64 n) { return __builtin_memcpy(a, b, n); }"),
];

impl CGen<'_> {
    pub(super) fn call(&mut self, target_sym: &str, callee_key: &str, args: &[TExpr], ty: &Type) -> Val {
        let sig = self.registry.get(callee_key);
        let mut vals = Vec::with_capacity(args.len());
        for (i, arg) in args.iter().enumerate() {
            let param = sig.and_then(|f| f.param_types.get(i));
            // A method called on an inline struct receives its address.
            let by_address = self.is_agg(&arg.ty) && param.is_some_and(|p| !self.is_agg(p));
            let (v, ty) = if by_address { (self.object(arg), &Type::Ptr) } else { (self.expr(arg), &arg.ty) };
            vals.push(self.keep(v, ty, args[i + 1..].iter().any(has_effects)).s);
        }
        let name = match sig.filter(|f| f.is_extern) {
            Some(f) => {
                for (v, ty) in vals.iter_mut().zip(&f.param_types) {
                    if as_c(ty) == Type::Narrow(Narrow::I32) {
                        *v = format!("(int){v}");
                    }
                }
                // Behind `...` every integer takes a whole register or stack
                // slot, as in the assembly backends.
                for (v, arg) in vals.iter_mut().zip(args).skip(f.param_types.len()) {
                    if !arg.ty.is_float() {
                        *v = format!("(i64){v}");
                    }
                }
                self.extern_name(f)
            }
            None => func_name(target_sym),
        };
        let cast = match ty {
            _ if !sig.is_some_and(|f| f.is_extern) => String::new(),
            Type::Bool | Type::U8 => "(u8)".to_string(),
            Type::Narrow(_) => format!("({})", self.ctype(ty)),
            _ => String::new(),
        };
        self.call_result(&format!("{cast}{name}({})", vals.join(", ")), ty)
    }

    pub(super) fn call_indirect(&mut self, callee: &TExpr, args: &[TExpr], ty: &Type) -> Val {
        let Type::Fn { params, ret } = &callee.ty else {
            unreachable!("indirect call through a non-function value")
        };
        let mut all = vec![callee];
        all.extend(args);
        let vals = self.seq(&all);
        let ret = self.ctype(ret);
        let params = self.param_list(params);
        let args = vals[1..].iter().map(|v| v.s.as_str()).collect::<Vec<_>>().join(", ");
        self.call_result(&format!("(({ret} (*)({params})){})({args})", vals[0].s), ty)
    }

    fn call_result(&mut self, call: &str, ty: &Type) -> Val {
        if *ty == Type::Void {
            self.line(&format!("{call};"));
            return Val::atom("");
        }
        self.spill(&Val::text(call, false), ty)
    }

    /// Declares an extern under a private name bound to the real symbol, so
    /// QED prototypes never clash with C builtins or with each other.
    pub(super) fn extern_name(&mut self, f: &TFuncRef) -> String {
        let sym = f.target_sym.strip_prefix('_').unwrap_or(&f.target_sym);
        // The ABIs disagree on who clears the bits above a narrow result.
        // Reading the whole register and masking it is right for all of them.
        let ret = match f.return_type {
            _ if f.ret_is_i32 => "int".into(),
            ref ty if is_narrow(ty, self.layouts) => "unsigned".into(),
            _ => self.ctype(&f.return_type),
        };
        let types: Vec<Type> = f.param_types.iter().map(as_c).collect();
        let mut params = self.param_list(&types);
        if f.variadic {
            params += ", ...";
        }
        let doubles = |n: usize| {
            f.return_type == Type::Float && f.param_types.len() == n && f.param_types.iter().all(|p| *p == Type::Float)
        };
        if doubles(1) && LIBM1.contains(&sym) || doubles(2) && LIBM2.contains(&sym) {
            if self.externs.insert(sym.into(), sym.into()).is_none() {
                self.extern_decls.push(Item::new(&[sym], format!("double {sym}({params});\n")));
            }
            return sym.to_string();
        }
        let key = format!("{ret}|{sym}|{params}");
        if let Some(name) = self.externs.get(&key) {
            return name.clone();
        }
        // The number depends on the declaration alone, so an edit elsewhere in
        // the program leaves the text of a unit as it was.
        let mut number = super::units::number(&key);
        let taken = |name: &String| self.externs.values().any(|other| other == name);
        let name = loop {
            let name = format!("x{number}{}", &func_name(sym)[1..]);
            if !taken(&name) {
                break name;
            }
            number = number.wrapping_add(1);
        };
        if let Some((_, _, _, body)) = KNOWN.iter().find(|k| (k.0, k.1, k.2) == (sym, ret.as_str(), params.as_str())) {
            self.extern_decls.push(Item::new(&[&name], format!("static inline {ret} {name}{body}\n")));
            self.externs.insert(key, name.clone());
            return name;
        }
        let text = format!("extern {ret} {name}({params}) QSYM({});\n", c_string(sym));
        self.extern_decls.push(Item::new(&[&name], text));
        self.externs.insert(key, name.clone());
        name
    }
}
