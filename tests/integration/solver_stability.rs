use std::collections::BTreeMap;

use qed::prover::linear::{Form, LinExpr, Rat};
use qed::prover::VerifyMode;
use qed::prover::solver::{Cond, Origin, ProveOutcome, Solver, Symbol};

#[test]
fn rational_rounding_handles_full_precision_bounds() {
    let min = i128::MIN;
    let max = i128::MAX;
    for n in [min, min + 1, min + 2, -3, -2, -1, 0, 1, 2, 3, max - 2, max - 1, max] {
        for d in [1, 2, 3, 5, 1 << 63, max - 1, max] {
            let x = Rat::new(n, d).unwrap();
            let floor = n.div_euclid(d);
            let ceil = floor + i128::from(n.rem_euclid(d) != 0);
            assert_eq!((x.floor_i128(), x.ceil_i128()), (floor, ceil), "{n}/{d}");
        }
    }
    assert!(Rat::new(min, -1).is_none());
    assert!(Rat::new(0, 0).is_none());
    assert!(Rat::from_int(max).add(Rat::from_int(1)).is_none());
    assert!(Rat::from_int(min).neg().is_none());
}

/// Deterministic pseudo-random numbers in `lo..=hi`.
struct Dice(u64);

impl Dice {
    fn roll(&mut self, lo: i128, hi: i128) -> i128 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        lo + ((self.0 >> 33) as i128).rem_euclid(hi - lo + 1)
    }

    fn form(&mut self, vars: usize, depth: usize) -> Form {
        match if depth == 0 { 0 } else { self.roll(0, 4) } {
            1 => Form::and(self.form(vars, depth - 1), self.form(vars, depth - 1)),
            2 => Form::or(self.form(vars, depth - 1), self.form(vars, depth - 1)),
            _ => {
                let mut row = LinExpr::constant(self.roll(-7, 7));
                for v in 0..vars {
                    row = row.add_scaled(&LinExpr::var(v), self.roll(-3, 3)).unwrap();
                }
                Form::le(&row, &LinExpr::constant(0))
            }
        }
    }
}

fn holds(form: &Form, point: &BTreeMap<usize, i64>) -> bool {
    match form {
        Form::True => true,
        Form::False | Form::Opaque => false,
        Form::Le(row) => row.expr.eval(point).unwrap() <= 0,
        Form::And(a, b) => holds(a, point) && holds(b, point),
        Form::Or(a, b) => holds(a, point) || holds(b, point),
    }
}

#[test]
fn verdicts_agree_with_every_assignment_of_small_ranges() {
    const VARS: usize = 4;
    let mut dice = Dice(7);
    let mut solver = Solver::default();
    let (mut proven, mut disproven) = (0, 0);
    for case in 0..4000 {
        solver.start_function();
        let ranges: Vec<_> = (0..VARS).map(|_| (dice.roll(-3, 0), dice.roll(0, 3))).collect();
        for &range in &ranges {
            solver.add_symbol(Symbol {
                name: String::new(),
                range,
                origin: Origin::Free,
            });
        }
        let path: Vec<Cond> =
            (0..dice.roll(0, 5)).map(|_| Cond::new(dice.form(VARS, 2))).collect();
        let goal = dice.form(VARS, 2);

        let mut points = vec![BTreeMap::new()];
        for (v, &(lo, hi)) in ranges.iter().enumerate() {
            points = points
                .into_iter()
                .flat_map(|p| (lo..=hi).map(move |x| {
                    let mut p = p.clone();
                    p.insert(v, x as i64);
                    p
                }))
                .collect();
        }
        let on_path = |p: &&BTreeMap<usize, i64>| path.iter().all(|c| holds(c.form(), p));
        let refuted = points.iter().filter(on_path).any(|p| !holds(&goal, p));
        assert!(!solver.is_unsat(&path) || !points.iter().any(|p| on_path(&p)), "case {case}");
        match solver.prove(&path, false, &goal) {
            ProveOutcome::Proven => {
                proven += 1;
                assert!(!refuted, "case {case}: accepted a false goal");
            }
            ProveOutcome::Disproven(model) => {
                disproven += 1;
                assert!(refuted, "case {case}: rejected a true goal");
                let mut point = model.values;
                for v in 0..VARS {
                    point.entry(v).or_insert(0);
                }
                assert!(on_path(&&point) && !holds(&goal, &point), "case {case}: not a model");
            }
            ProveOutcome::Unknown => {}
        }
    }
    assert!(proven > 800 && disproven > 1800, "{proven} {disproven}");
}

#[test]
fn many_alternatives_do_not_hide_a_plain_fact() {
    // Ten joins of two paths each expand past the limit for one query.
    let mut solver = Solver::default();
    for name in ["x", "y"] {
        solver.add_symbol(Symbol { name: name.into(), range: (0, 100), origin: Origin::Free });
    }
    let (x, y) = (LinExpr::var(0), LinExpr::var(1));
    let at_least = |e: &LinExpr, n| Form::le(&LinExpr::constant(n), e);
    let mut path = vec![Cond::new(Form::lt(&x, &y))];
    for n in 0..10 {
        path.push(Cond::new(Form::or(at_least(&x, n), at_least(&y, n))));
    }
    assert!(solver.proven(&path, &at_least(&y, 1)));
    assert!(matches!(solver.prove(&path, false, &at_least(&y, 50)), ProveOutcome::Unknown));
}

#[test]
fn no_program_takes_the_solver_forever() {
    // Each loop is followed several times for the guesses of the one around
    // it, which is exponential without a limit on the work.
    let depth = 14;
    let open: String = (0..depth).map(|i| format!("let i{i} = 0; while i{i} < a.len {{\n")).collect();
    let close: String = (0..depth).rev().map(|i| format!("i{i} += 1; }}\n")).collect();
    let nested = format!("fn f(a: int[]) {{ let s = 0;\n{open} prove(s < 5 || a[s] > 2); s += i3 + i7;\n{close} }}\nfn main() {{ }}");
    // Many joins of values that depend on each other.
    let steps: String = (0..250)
        .map(|i| {
            let (x, y, z) = (i % 7, (i + 1) % 7, (i + 3) % 7);
            format!("if a[{i}] > x{x} {{ x{x} += a[{y}] % 9; }} else {{ x{y} -= 1; }}\nprove(x{x} > x{z} - 100 || x{z} <= 3);\n")
        })
        .collect();
    let locals: String = (0..7).map(|i| format!("let x{i} = {i};\n")).collect();
    let joined = format!("fn f(a: int[]) requires a.len > 5000 {{\n{locals}{steps}}}\nfn main() {{ }}");
    for source in [nested, joined] {
        let start = std::time::Instant::now();
        let count = || {
            let report = super::prover_audit::verify(&source, VerifyMode::Hybrid).unwrap_or_else(|e| panic!("{e}"));
            (report.proven_count(), report.runtime_count())
        };
        let first = count();
        assert!(first.1 > 0, "nothing was left to a runtime check");
        // The limit counts steps and not time, so the verdicts do not change.
        assert_eq!(first, count());
        assert!(start.elapsed().as_secs() < 120, "{:?}", start.elapsed());
    }
}
