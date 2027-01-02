//! print, println and string building.
use crate::backend::format::{Template, FORMAT, PRINT};
use crate::sema::ir::{Stream, TExpr};
use crate::syntax::ast::{FmtSpec, Type};

use super::names::c_string;
use super::value::Val;
use super::CGen;

pub(super) const RUNTIME_NAMES: &[&str] =
    &["QVal", "qed_rt_print", "qed_rt_format", "qed_rt_first_test", "qed_rt_test_passed"];

/// Follows the prelude in programs that need the runtime.
pub(super) const RUNTIME_DECLS: &str = "\
typedef union { i64 i; double f; const void *p; } QVal;
void qed_rt_print(const char *, const QVal *, i64);
char *qed_rt_format(const char *, const QVal *, void **);
int qed_rt_first_test(void);
void qed_rt_test_passed(const char *, i64);
";

impl CGen<'_> {
    pub(super) fn print(&mut self, newline: bool, to: Stream, args: &[TExpr]) {
        let template = Template::print(args, newline, self.layouts);
        if let (Some(text), Stream::Out) = (template.literal(), to) {
            self.line(&format!("printf(\"%s\", {});", c_string(&text)));
            return;
        }
        let values = self.values(&template);
        self.line(&format!("{PRINT}({}, {values}, {});", c_string(&template.text), to as u8));
    }

    pub(super) fn str_build(&mut self, parts: &[TExpr], specs: &[FmtSpec], arena: Option<usize>) -> Val {
        let slot = arena.map_or("0".into(), |s| format!("&{}", self.slot_names[s]));
        if specs.is_empty() && parts.iter().all(|p| p.ty == Type::Str) {
            return self.join(parts, &slot);
        }
        let template = Template::string(parts, specs, self.layouts);
        let values = self.values(&template);
        let t = format!("t{}", self.id());
        self.line(&format!("void *{t} = {FORMAT}({}, {values}, {slot});", c_string(&template.text)));
        Val::atom(t)
    }

    /// Evaluates the values of a template into an array and names it.
    fn values(&mut self, template: &Template) -> String {
        self.uses_runtime = true;
        if template.values.is_empty() {
            return "0".into();
        }
        let id = self.id();
        self.line(&format!("QVal a{id}[{}];", template.values.len()));
        for (i, value) in template.values.iter().enumerate() {
            let v = self.expr(value).s;
            self.line(&match value.ty {
                Type::Float | Type::F32 => format!("a{id}[{i}].f = {v};"),
                Type::Int | Type::U8 | Type::Narrow(_) | Type::Bool | Type::Enum(_, _) => format!("a{id}[{i}].i = {v};"),
                _ => format!("a{id}[{i}].p = (const void *){v};"),
            });
        }
        format!("a{id}")
    }

    fn join(&mut self, parts: &[TExpr], slot: &str) -> Val {
        let id = self.id();
        let k = parts.len();
        self.line(&format!("const char *s{id}[{k}]; i64 n{id}[{k}];"));
        for (i, part) in parts.iter().enumerate() {
            let v = self.expr(part);
            self.line(&format!("s{id}[{i}] = {}; n{id}[{i}] = qed_len(s{id}[{i}]);", v.s));
        }
        self.line(&format!("void *t{id} = qed_join({slot}, {k}, s{id}, n{id});"));
        Val::atom(format!("t{id}"))
    }
}
