//! Symbolic execution of one function: every path is followed once, and each
//! statement either proves its obligations or leaves a check in the program.
mod access;
mod arith;
mod call;
mod claim;
mod defined;
mod difference;
mod empty;
mod explain;
mod expr;
mod induction;
mod infer;
mod join;
mod loops;
mod moves;
mod objects;
mod obligation;
mod product;
mod state;
mod stmt;
mod summary;
mod values;

use crate::diagnostics::CompileError;
use crate::sema::ir::{TContract, TExprKind, TFunction, TStmt};
use crate::syntax::ast::{BinOp, Type};

use super::checks::Checks;
use super::effects::World;
use super::hash::{HashMap, HashSet};
use super::linear::{Form, LinExpr};
use super::replay::{Bodies, Machine};
use super::report::VerificationReport;
use super::solver::{ProveOutcome, Solver};
use super::walk::each_expr;
use super::VerifyMode;

use arith::Term;
use difference::MachineInt;
pub(super) use infer::{QUICK, SPARE, WORK};
use infer::{Inference, Known};
use loops::Loop;
use objects::Object;
use state::{SymState, SymVal};
pub(in crate::prover) use values::part_name;
pub(crate) use explain::has_statement;
pub(super) use summary::{compute_summaries, Summaries};

/// Verifies a function and says which of its checks have to stay.
pub(super) fn verify_function(
    func: &TFunction,
    world: &World,
    summaries: &Summaries,
    bodies: &Bodies,
    mode: VerifyMode,
    work: usize,
    solver: &mut Solver,
    report: &mut VerificationReport,
) -> Result<Checks, CompileError> {
    let mode = if func.strict { VerifyMode::Strict } else { mode };
    let mut verifier = FnVerifier::new(func, world, summaries, mode, solver, report);
    verifier.machine = Some(Machine::new(world, bodies));
    verifier.inference = Inference::allowed(work);
    let mut state = SymState::default();
    verifier.parameters(&mut state, func);
    verifier.inputs = verifier.solver.symbol_count();
    verifier.assume_contracts(&mut state, &func.requires);
    verifier.verify_block(&func.body, &mut state)?;
    Ok(verifier.checks)
}

/// The fields taken for natural numbers to which the function may write a
/// negative one. None if it could not be followed.
pub(super) fn negative_writes(
    func: &TFunction,
    world: &World,
    summaries: &Summaries,
    solver: &mut Solver,
) -> Option<Vec<usize>> {
    let mut report = VerificationReport::new();
    let mut verifier = FnVerifier::new(func, world, summaries, VerifyMode::Hybrid, solver, &mut report);
    verifier.negative = Some(Vec::new());
    let mut state = SymState::default();
    verifier.parameters(&mut state, func);
    verifier.assume_contracts(&mut state, &func.requires);
    verifier.verify_block(&func.body, &mut state).ok()?;
    verifier.negative
}

struct FnVerifier<'a> {
    func: &'a TFunction,
    world: &'a World<'a>,
    mode: VerifyMode,
    solver: &'a mut Solver,
    report: &'a mut VerificationReport,
    checks: Checks,
    /// Runs counterexamples. A summary has none.
    machine: Option<Machine<'a>>,
    /// The first unknowns are the inputs, this many.
    inputs: usize,

    summaries: &'a Summaries,
    /// Functions looked up in `summaries`, including misses.
    read_summaries: HashSet<&'a str>,
    /// The state and result at every exit, collected to build a summary.
    /// Obligations are assumed then: the function is verified separately.
    exits: Option<Vec<(SymState, Option<SymVal>)>>,

    /// Collected by `negative_writes`.
    negative: Option<Vec<usize>>,

    objects: Vec<Object>,
    /// Inline struct fields by `(object, offset)`.
    inline: HashMap<(usize, usize), usize>,
    /// Objects a caller can name by a path from its arguments.
    entry_objects: HashSet<usize>,
    /// The variables of each module, by symbol.
    variables: HashMap<&'a str, usize>,
    /// Lengths of the literals among the strings.
    strings: Vec<Option<usize>>,
    terms: HashMap<Term, LinExpr>,

    loops: Vec<Loop<'a>>,
    /// For each of `loops`.
    known: Vec<Known>,
    inference: Inference,
    /// Pending deferred statements of every open block.
    defers: Vec<Vec<&'a TStmt>>,
    /// Inside a contract that is evaluated for its meaning. What it has to
    /// prove itself is up to `gap`.
    in_contract: bool,
    /// Set while `gap` verifies the operations of a contract.
    inside: Option<defined::Inside<'a>>,
}

impl<'a> FnVerifier<'a> {
    fn new(
        func: &'a TFunction,
        world: &'a World<'a>,
        summaries: &'a Summaries,
        mode: VerifyMode,
        solver: &'a mut Solver,
        report: &'a mut VerificationReport,
    ) -> Self {
        solver.start_function();
        Self {
            func,
            world,
            mode,
            solver,
            report,
            checks: Checks::default(),
            machine: None,
            inputs: 0,
            summaries,
            read_summaries: HashSet::default(),
            exits: None,
            negative: None,
            objects: Vec::new(),
            inline: HashMap::default(),
            entry_objects: HashSet::default(),
            variables: HashMap::default(),
            strings: Vec::new(),
            terms: HashMap::default(),
            loops: Vec::new(),
            known: Vec::new(),
            inference: Inference::default(),
            defers: Vec::new(),
            in_contract: false,
            inside: None,
        }
    }

    /// Looks at a value that is about to be written to a field.
    fn watch_write(&mut self, state: &SymState, owner: &Type, offset: usize, val: &SymVal) {
        if self.negative.is_none() {
            return;
        }
        let Some(field) = self.world.owned_field(owner, offset).filter(|&f| self.world.is_natural_field(f)) else { return };
        let natural = match val {
            SymVal::Lin(e) => self.proven(state, &Form::le(&LinExpr::constant(0), e)),
            _ => self.unreachable(state),
        };
        if let (false, Some(negative)) = (natural, &mut self.negative) {
            negative.push(field);
        }
    }

    /// Neither a summary, which assumes every obligation, nor an attempt to
    /// find invariants says anything about the checks of the function.
    fn is_recording(&self) -> bool {
        self.exits.is_none() && self.inference.trying == 0
    }

    fn prove(&mut self, state: &SymState, goal: &Form) -> ProveOutcome {
        self.solver.prove(&state.path, state.opaque, goal)
    }

    fn proven(&mut self, state: &SymState, goal: &Form) -> bool {
        self.solver.proven(&state.path, goal)
    }

    fn unreachable(&mut self, state: &SymState) -> bool {
        self.solver.is_unsat(&state.path)
    }

    /// The meaning of a contract in this state.
    fn contract(&mut self, contract: &'a TContract, state: &mut SymState) -> Form {
        let outer = std::mem::replace(&mut self.in_contract, true);
        let val = self.eval(&contract.expr, state);
        self.in_contract = outer;
        // Only obligations fail, and here a contract has none.
        val.map_or(Form::Opaque, SymVal::form)
    }

    fn assume_contracts(&mut self, state: &mut SymState, contracts: &'a [TContract]) {
        // A product has bounds only if those of its factors are known, and the
        // later facts may state them. So such contracts are read once more.
        let multiplies = |contract: &TContract| {
            let mut found = false;
            each_expr(&contract.expr, &mut |e| {
                found |= matches!(e.kind, TExprKind::Binary { op: BinOp::Mul | BinOp::Div | BinOp::Mod, .. });
            });
            found
        };
        let again = contracts.iter().filter(|contract| multiplies(contract));
        for contract in contracts.iter().chain(again) {
            let form = self.contract(contract, state);
            state.assume(form);
        }
    }
}
