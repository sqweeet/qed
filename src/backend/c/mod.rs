//! C backend, the default for builds on their own platform. The system C
//! compiler already links every program, so handing it C instead of assembly
//! buys its vectorizer and scheduler without a new dependency.
//!
//! Every expression becomes C statements in source order plus one C
//! expression without side effects, so C's unspecified evaluation order never
//! shows. Where ISO C leaves a QED operation undefined, the text or the flags
//! in `backend::toolchain` define it. `--safe` IR (state machines, encoded
//! constants) stays on the assembly backends.
mod alias;
mod alloc;
mod call;
mod constants;
mod expr;
mod names;
mod ops;
mod pool;
mod print;
mod reach;
mod statics;
mod stmt;
mod structs;
mod units;
mod value;

use std::collections::{BTreeSet, HashMap};
use std::fmt::Write;
use std::path::Path;

use crate::sema::externs::{as_c, is_narrow};
use crate::sema::ir::{CheckedProgram, Static, StructLayout, TFuncRef, TFunction};
use crate::syntax::ast::{Narrow, Type};

pub use pool::Pooled;

use names::{c_string, func_name};
use units::{Function, Item, Parts};

const PRELUDE: &str = concat!(include_str!("../runtime/whole.h"), include_str!("libc.h"), include_str!("../runtime/memory.h"), include_str!("prelude.h"));

struct CGen<'a> {
    layouts: &'a HashMap<String, StructLayout>,
    registry: &'a HashMap<String, TFuncRef>,
    statics: &'a [Static],
    callbacks: &'a HashMap<String, Vec<Type>>,
    /// Stores for struct literals in the function being generated.
    stores: usize,
    /// Text of the function being generated.
    out: String,
    /// Declared extern prototypes and their private names.
    externs: HashMap<String, String>,
    extern_decls: Vec<Item>,
    /// Value struct sizes that need a C type.
    agg_sizes: BTreeSet<usize>,
    c_structs: structs::CStructs,
    slot_types: &'a [Type],
    slot_names: Vec<String>,
    result_slot: Option<usize>,
    file: String,
    /// `continue` target of each enclosing loop; None means C `continue`.
    loops: Vec<Option<String>>,
    next_id: usize,
    debug: Option<Vec<&'a Path>>,
    uses_runtime: bool,
    /// Structs whose freed blocks are kept for the next object.
    pooled: Pooled,
}

/// The program as one C text. `debug` holds the path of every module. With it
/// the text keeps variable names and maps every statement to its QED line.
pub fn emit_c<'a>(program: &'a CheckedProgram, test_mode: bool, debug: Option<Vec<&'a Path>>, pooled: Pooled) -> String {
    parts(program, test_mode, debug, pooled).whole()
}

/// The program as C texts that compile on their own, see `units.rs`.
pub fn emit_units(program: &CheckedProgram, test_mode: bool, pooled: Pooled) -> Vec<String> {
    parts(program, test_mode, None, pooled).units()
}

fn parts<'a>(program: &'a CheckedProgram, test_mode: bool, debug: Option<Vec<&'a Path>>, pooled: Pooled) -> Parts {
    let mut g = CGen {
        layouts: &program.struct_layouts,
        registry: &program.func_registry,
        statics: &program.statics,
        callbacks: &program.callbacks,
        stores: 0,
        out: String::new(),
        externs: HashMap::new(),
        extern_decls: Vec::new(),
        agg_sizes: BTreeSet::new(),
        c_structs: structs::CStructs::default(),
        slot_types: &[],
        slot_names: Vec::new(),
        result_slot: None,
        file: String::new(),
        loops: Vec::new(),
        next_id: 0,
        debug,
        uses_runtime: false,
        pooled,
    };

    let tests: &[TFunction] = if test_mode { &program.tests } else { &[] };
    let reached = reach::reachable(&program.functions, tests);
    let mut functions: Vec<Function> = reached.iter().copied().chain(tests).map(|f| g.function(f)).collect();
    if g.debug.is_some() {
        if let Some(last) = functions.last_mut() {
            last.body.push_str("\n#line 1 \"<qedc>\"\n");
        }
    }
    if test_mode {
        functions.push(g.test_main(tests));
    } else if let Some(main) = program.functions.iter().find(|f| f.is_entry_main) {
        functions.push(g.entry_main(main));
    }

    let pools = g.pooled.any();
    let mut types = Vec::new();
    if g.uses_runtime {
        types.push(Item::new(print::RUNTIME_NAMES, print::RUNTIME_DECLS.into()));
    }
    for size in &g.agg_sizes {
        let text = format!("typedef struct QANY {{ i64 w[{}]; }} ag{size};\n", size / 8);
        types.push(Item::new(&[&format!("ag{size}")], text));
    }
    types.append(&mut g.c_structs.items);
    Parts {
        // Every unit has to agree on what a failed check does.
        switches: if super::contains_failures(program) { "#define QED_CONTAINED 1\n" } else { "" },
        prelude: PRELUDE,
        pools,
        elements: alias::element_types(program, reached.iter().copied().chain(tests)),
        types,
        objects: statics::objects(&program.statics),
        externs: g.extern_decls,
        functions,
    }
}

impl<'a> CGen<'a> {
    /// Ends the text with a blank in debug builds: every line break would move
    /// the rest of a statement to the next QED line.
    fn line(&mut self, text: &str) {
        self.out.push_str(text);
        self.out.push(if self.debug.is_some() { ' ' } else { '\n' });
    }

    fn id(&mut self) -> usize {
        self.next_id += 1;
        self.next_id
    }

    fn temp(&mut self) -> String {
        format!("t{}", self.id())
    }

    fn is_agg(&self, ty: &Type) -> bool {
        ty.is_value_aggregate(self.layouts)
    }

    fn ctype(&mut self, ty: &Type) -> String {
        if let Some(name) = self.c_struct(ty) {
            return name;
        }
        if self.is_agg(ty) {
            let size = ty.size_bytes_with(self.layouts).max(8);
            self.agg_sizes.insert(size);
            return format!("ag{size}");
        }
        match ty {
            Type::Int | Type::Enum(_, _) => "i64",
            Type::U8 => "u8",
            Type::Narrow(n) => match n {
                Narrow::I8 => "signed char",
                Narrow::U8 => "u8",
                Narrow::I16 => "short",
                Narrow::U16 => "unsigned short",
                Narrow::I32 => "int",
                Narrow::U32 => "unsigned",
                // The operations that differ cast to `u64` themselves.
                Narrow::U64 => "i64",
            },
            Type::Float => "double",
            Type::F32 => "float",
            Type::Bool => "qbool",
            Type::Slice(_) => "Sl *",
            Type::Void => "void",
            _ => "void *",
        }
        .to_string()
    }

    fn param_list(&mut self, types: &[Type]) -> String {
        let types: Vec<String> = types.iter().map(|t| self.ctype(t)).collect();
        if types.is_empty() { "void".into() } else { types.join(", ") }
    }

    fn function(&mut self, f: &'a TFunction) -> Function {
        self.slot_types = &f.slot_types;
        self.slot_names = names::slot_names(&f.slot_names, self.debug.is_some());
        self.result_slot = f.result_slot;
        if let Some(modules) = &self.debug {
            let path = module_id(&f.key).and_then(|id| modules.get(id));
            self.file = path.map_or_else(|| c_string(&f.file), |p| c_string(&p.display().to_string()));
        }
        self.next_id = 0;
        self.stores = 0;

        let ret = self.ctype(&f.return_type);
        let declared = self.callbacks.get(&f.sym_name);
        let mut params = Vec::new();
        let mut packed = Vec::new();
        for (i, (_, slot, ty)) in f.params.iter().enumerate() {
            let name = self.slot_names[*slot].clone();
            params.push(match declared.map(|types| &types[i]).filter(|ty| is_narrow(ty, self.layouts)) {
                Some(narrow) => {
                    let c = if *narrow == Type::Bool { "u8".to_string() } else { self.ctype(&as_c(narrow)) };
                    packed.push(format!("QCLEAR({name}c); i64 {name} = {name}c;"));
                    format!("QPACKED({c}) {name}c")
                }
                None => format!("{} {name}", self.ctype(ty)),
            });
        }
        let params = if params.is_empty() { "void".into() } else { params.join(", ") };
        let name = func_name(&f.sym_name);
        let signature = format!("{ret} {name}({params})");
        self.mark(f.span.line);
        let line = std::mem::take(&mut self.out);
        self.line(" {");
        packed.iter().for_each(|text| self.line(text));
        for (slot, ty) in f.slot_types.iter().enumerate() {
            if *ty == Type::Void {
                continue;
            }
            let name = self.slot_names[slot].clone();
            let is_param = f.params.iter().any(|p| p.1 == slot);
            if !is_param {
                let c = self.ctype(ty);
                let init = if self.is_agg(ty) { "{{0}}" } else { "0" };
                self.line(&format!("{c} {name} = {init};"));
            }
            // Slice headers never change, so the data pointer and the length
            // live in C locals where the optimizer can see them.
            if matches!(ty, Type::Slice(_)) {
                if is_param {
                    self.line(&format!("void *{name}_p = {name} ? {name}->p : 0; i64 {name}_n = {name} ? {name}->n : 0;"));
                } else {
                    self.line(&format!("void *{name}_p = 0; i64 {name}_n = 0;"));
                }
            }
        }
        self.stmts(&f.body);
        // The checker rejects a missing return, so this only follows endless loops.
        if self.is_agg(&f.return_type) {
            self.line(&format!("return ({ret}){{{{0}}}};"));
        } else if f.return_type != Type::Void {
            self.line("return 0;");
        }
        self.line("}");
        let body = std::mem::take(&mut self.out);
        Function { name, module: module_id(&f.key), is_library: f.is_library, line, signature, body }
    }

    fn main_function(&mut self, module: Option<usize>, params: &str, body: String) -> Function {
        let signature = format!("int main({params})");
        Function { name: "main".into(), module, is_library: false, line: String::new(), signature, body }
    }

    fn entry_main(&mut self, main: &TFunction) -> Function {
        let args = if main.main_has_args { "argc, argv" } else { "" };
        let call = format!("{}({args})", func_name(&main.sym_name));
        let end = self.pooled.end();
        let body = if main.return_type == Type::Void {
            format!(" {{ {call}; {end}return 0; }}\n")
        } else {
            format!(" {{ int code = (int){call}; {end}return code; }}\n")
        };
        self.main_function(module_id(&main.key), "int argc, char **argv", body)
    }

    fn test_main(&mut self, tests: &[TFunction]) -> Function {
        self.uses_runtime = true;
        self.line(" {");
        self.line("int first = qed_rt_first_test();");
        for (index, test) in tests.iter().enumerate() {
            let title = c_string(test.test_title.as_deref().unwrap_or(&test.name));
            let call = func_name(&test.sym_name);
            self.line(&format!("if (first <= {index}) {{ {call}(); qed_rt_test_passed({title}, {index}); }}"));
        }
        self.line(&format!("{}return 0; }}", self.pooled.end()));
        let body = std::mem::take(&mut self.out);
        self.main_function(tests.first().and_then(|t| module_id(&t.key)), "void", body)
    }

    /// Maps the C text that follows to a line of the QED source.
    fn mark(&mut self, line: usize) {
        if self.debug.is_some() && line > 0 {
            writeln!(self.out, "\n#line {line} {}", self.file).unwrap();
        }
    }
}

/// Function keys start with their module: `m3::name`.
fn module_id(key: &str) -> Option<usize> {
    key.strip_prefix('m')?.split_once("::")?.0.parse().ok()
}
