#!/usr/bin/env python3
"""Compares the verdicts of the prover with real executions of random programs.

    cargo build --release
    python3 tests/prover_fuzz.py --seed 1 --cases 2000
    python3 tests/prover_fuzz.py --cases 2000 --native 0.1

Three things are bugs: a check that fails although every visit was reported as
proven, a check that runs although the prover never visited it, and a
counterexample that does not make its check fail. `--native` also builds that
share of the programs with `--keep-checks` and compares their output.
For each case, `fuzzeffects.py` also writes a contract that calls methods which
change something: `E0411` has to refuse it if and only if it is not a copy.
"""
import argparse
import json
import multiprocessing
import os
from pathlib import Path
import random
import subprocess
import tempfile

import fuzzeffects
from fuzzgen import Gen
from fuzzlang import (FUEL, MAX, MIN, REPLAY_FUEL, WIDTHS, OutOfFuel, P, S, Block, If, Loop, Plain, Prove, Return, Run,
                      Slice, Trap, Vec, const, narrow)

ROOT = Path(__file__).resolve().parents[1]
EXE = '.exe' if os.name == 'nt' else ''
# The prover may know that a field is never negative, from all writes to it in
# the program. Half of the programs let anyone write anything, the others get
# structs without negative numbers.
WRITER = 'fn outside(s: *S, n: int) { s.a = n; s.b = n; s.n.x = n; s.n.y = n; g0 = n; g1 = n; let t = (n, n); }'
MAKER = 'let made = new S { a: 0, b: 0, n: P { x: 0, y: 0 }, d: make int[0] }; let none = new_vec<int>();'
writable = True

STRUCTS = ['import std.vec;', 'let g0 = 5;', 'let g1 = 0;', 'struct P { x: int; y: int; }', 'struct S { a: int; b: int; n: P; d: int[]; }']


def scope_filter(func, checks_of, rng):
    """Drops the claims that the profile refuted, except for a few."""
    for node, checks in checks_of:
        failed = sum(c.failed for c in checks)
        ran = failed + sum(c.passed for c in checks)
        node.dead = node.dead or (failed > 0 and rng.random() > 0.02) or (ran == 0 and rng.random() < 0.7)
        for c in checks:
            c.failed = c.passed = 0


def walk(block):
    for s in block.body:
        yield s
        for inner in ('then', 'other', 'body'):
            if isinstance(getattr(s, inner, None), Block):
                yield from walk(getattr(s, inner))


def value(rng, ty, pool, hint=None):
    """An argument. Pointers of one type are often equal."""
    if ty == 'int':
        return rng.choice([0, 1, 2, 3, 5, rng.randint(-4, 25), rng.randint(-4, 25), rng.randint(-4, 25),
                           MAX, MIN, rng.randint(MIN, MAX), 1 << 62])
    if ty == 'P':
        return P(field(rng), field(rng))
    if ty in WIDTHS:
        return narrow(ty, value(rng, 'int', pool))
    if ty == 'T':
        return field(rng), field(rng)
    if pool.get(ty) and rng.random() < 0.4:
        return rng.choice(pool[ty])
    if ty in ('int[]', 'V'):
        made = (Vec if ty == 'V' else Slice)(value(rng, 'int', pool) for _ in range(rng.choice([0, 1, 2, 3, 6, 20])))
    else:
        made = S(field(rng), field(rng), value(rng, 'P', pool), value(rng, 'int[]', {}))
    pool.setdefault(ty, []).append(made)
    return made


def field(rng):
    made = value(rng, 'int', {})
    return made if writable or made >= 0 else -(made + 1)


class Args(list):
    """The arguments and what the variables of the module hold."""
    def __init__(self, args, variables):
        super().__init__(args)
        self.globals = variables


def arguments(rng, func, tries=30):
    for _ in range(tries):
        pool = {}
        args = [value(rng, ty, pool) for _, ty in func.params]
        if func.accepts(args):
            return Args(args, {'g0': field(rng), 'g1': field(rng)})
    return None


def clone(args):
    seen = {}

    def one(v):
        if isinstance(v, P):
            return v.copy()
        if id(v) in seen:
            return seen[id(v)]
        if isinstance(v, S):
            seen[id(v)] = S(v.a, v.b, v.n.copy(), one(v.d))
        elif isinstance(v, Slice):
            seen[id(v)] = type(v)(v)
        else:
            return v
        return seen[id(v)]
    return Args([one(v) for v in args], args.globals)


def attempt(func, args, profiling=False, fuel=FUEL):
    """The check that stopped the function, if any. 'unknown' if it takes too
    many steps or too much memory to run here."""
    try:
        func.call(Run(profiling, args.globals, fuel), args)
    except Trap as t:
        return t.args[0]
    except (OutOfFuel, RecursionError):
        return 'unknown'
    return None


def program(rng):
    gen, funcs = Gen(rng), []
    for index in range(rng.choice([1, 1, 2, 2, 3])):
        func, pending = gen.function(index)
        for _ in range(40):
            args = arguments(rng, func)
            if args:
                attempt(func, args, True)
        for settle in pending:
            settle()
        claims = []
        returns = []
        for s in walk(func.body):
            if isinstance(s, Prove):
                claims.append((s, [s.check]))
            elif isinstance(s, Loop):
                claims.extend((inv, inv.checks) for inv in s.invariants)
            elif isinstance(s, Return):
                returns.append(s)
            elif getattr(s, 'check', None):
                c = s.check
                if c.failed > 3 * c.passed and isinstance(s, Plain) and not s.text.startswith('let'):
                    s.dead = True
                c.failed = c.passed = 0
        for i, ens in enumerate(func.ensures):
            claims.append((ens, [r.checks[i] for r in returns if r.checks]))
        scope_filter(func, claims, rng)
        gen.funcs.append(func)
        funcs.append(func)
    return funcs


def render(funcs, main):
    """The source, and the checks by line and kind."""
    out = [(line, []) for line in STRUCTS]
    where = {}
    for func in funcs:
        start = len(out) + 1
        func.lines(out)
        where.update((n, func) for n in range(start, len(out) + 1))
    checks = {}
    for n, (_, found) in enumerate(out, 1):
        for c in found:
            c.line = n
            c.func = where[n]
            key = (n, c.kind, c.cond.text if c.kind == 'ensures' else None)
            checks.setdefault(key, []).append(c)
    out.extend((line, []) for line in main)
    # The language has no literal for the smallest int.
    source = '\n'.join(line for line, _ in out) + '\n'
    return source.replace(str(MIN), f'({MIN + 1} - 1)'), checks


def from_model(rng, func, model):
    """Arguments with the values of a counterexample. What it leaves open is
    random the first time and zero later."""
    pool, loose, rest = {}, rng.random() < 0.5, rng.choice([0, 1, -1, 7])

    def number(name):
        if name in model:
            return model[name]
        return 0 if not loose else field(rng) if '.' in name else value(rng, 'int', {})

    def cells(name):
        n = model.get(name + '.len', rng.choice([0, 1, 3]) if loose else 0)
        return Slice(value(rng, 'int', {}) if loose else rest for _ in range(n)) if n <= 5000 else None

    args = []
    for name, ty in func.params:
        if ty == 'int':
            args.append(number(name))
        elif ty in WIDTHS:
            args.append(narrow(ty, number(name)))
        elif ty == 'T':
            args.append((number(name + '.0'), number(name + '.1')))
        elif ty == 'P':
            args.append(P(number(name + '.x'), number(name + '.y')))
        elif pool.get(ty) and rng.random() < 0.3:
            args.append(rng.choice(pool[ty]))
        else:
            if ty in ('int[]', 'V'):
                made = cells(name)
                made = made if ty != 'V' or made is None else Vec(made)
            else:
                d = cells(name + '.d')
                made = None if d is None else S(number(name + '.a'), number(name + '.b'),
                                                P(number(name + '.n.x'), number(name + '.n.y')), d)
            if made is None:
                return None
            pool.setdefault(ty, []).append(made)
            args.append(made)
    return Args(args, {n: model[n] if n in model else field(rng) if loose else 0 for n in ('g0', 'g1')})


def verify(qedc, path):
    proc = subprocess.run([qedc, 'verify', path, '--json'], capture_output=True, text=True, timeout=60)
    if 'panicked' in proc.stderr:
        raise AssertionError('the compiler panicked: ' + proc.stderr)
    return json.loads(proc.stdout)


def drop(check):
    """Removes a refuted claim, so that the rest of the program is looked at."""
    node = check.node
    if isinstance(node, Plain) and node.text.startswith('let'):
        name = node.text.split()[1]
        if not node.check.kind.startswith(('array', 'division')) and not node.text.split('= ')[1].startswith('f'):
            return False
        node.text, node.run, node.check = f'let {name} = 7;', lambda f: f.__setitem__(name, 7), None
        return name.startswith('x')
    if node is None:
        return False
    node.dead = True
    return True


def refuted_checks(checks, error, path):
    """The checks that an error of the prover is about."""
    here = [c for (n, _, _), cs in checks.items() if n == error['line'] and error['file'] == path.name for c in cs]
    # One return may have several postconditions.
    here = [c for c in here if c.cond is not None and f"'{c.cond.text}'" in error['message']] or here
    # An invariant may hold on entry and never after a pass of the loop.
    return [c for c in here if c.kind in error['message']] or here


def doubt(rng, here, error):
    """What is wrong with a refutation: None if the check fails here too, or
    if its values cannot be tried here."""
    func, model = here[0].func, error.get('counterexample')
    if model is None:
        # It fails each time the program gets there, which may be never.
        for c in here:
            c.passed = 0
        for _ in range(200):
            args = arguments(rng, func)
            if args:
                attempt(func, args)
        return ('error', json.dumps(error)) if any(c.passed for c in here) else None
    ended = False
    for _ in range(60):
        args = from_model(rng, func, model)
        if args and func.accepts(args):
            stop = attempt(func, clone(args), fuel=REPLAY_FUEL)
            if stop in here:
                return None
            ended |= stop != 'unknown'
    # An array of this size cannot be made here.
    if ended and all(v <= 5000 for k, v in model.items() if k.endswith('.len')):
        return 'counterexample', f'line {error["line"]}: {error["message"]} {model}'
    return None


def case(job):
    qedc, seed, native, root = job
    rng = random.Random(seed)
    stats = dict(programs=0, rejected=0, proven=0, runtime=0, refuted=0, runs=0, native=0, slow=0, effects=1)
    path = Path(root) / f'{os.getpid()}.qed'
    # Its own numbers, so that a seed still gives the same program below.
    luck = random.Random(f'effects {seed}')
    found = fuzzeffects.check(qedc, luck, path, seed, luck.random() < native)
    global writable
    writable = rng.random() < 0.5
    main = [WRITER] * writable + [f'fn main() {{ {MAKER} }}']
    try:
        funcs = program(rng)
    except RecursionError:
        return stats, found
    for _ in range(8):
        source, checks = render(funcs, main)
        path.write_text(source, encoding='utf-8')
        try:
            data = verify(qedc, path)
        except subprocess.TimeoutExpired:
            stats['slow'] += 1
            found.append(('timeout', seed, '', source))
            return stats, found
        if data['ok']:
            break
        error = data['errors'][0]
        here = refuted_checks(checks, error, path)
        if not here or not 'E0400' <= error['code'] <= 'E0405' and error['code'] not in ('E0314', 'E0319'):
            stats['rejected'] += 1
            if error['code'] not in ('E0406', 'E0407', 'E0301'):
                found.append(('error', seed, json.dumps(error), source))
            return stats, found
        stats['refuted'] += 1
        bug = doubt(rng, here, error)
        if bug:
            found.append((bug[0], seed, bug[1], source))
        if not drop(here[0]):
            stats['rejected'] += 1
            return stats, found
    else:
        return stats, found

    stats['programs'] += 1
    verdicts = {}
    for o in data['obligations']:
        if o['file'] != path.name:
            continue
        key = (o['line'], o['kind'], o['description'] if o['kind'] == 'ensures' else None)
        verdicts.setdefault(key, []).append(o['status'])
        stats['proven' if o['status'] == 'proven' else 'runtime'] += 1
    for cs in checks.values():
        for c in cs:
            c.failed = c.passed = 0
    for func in funcs:
        for _ in range(60):
            args = arguments(rng, func)
            if args:
                stats['runs'] += 1
                attempt(func, args)
    for key, cs in checks.items():
        status = verdicts.get(key)
        failed, passed = sum(c.failed for c in cs), sum(c.passed for c in cs)
        if key[1] == 'assert' and status is None:
            continue
        if status is None and failed + passed:
            found.append(('unvisited', seed, f'line {key[0]}: {key[1]}', source))
        elif failed and all(s == 'proven' for s in status):
            found.append(('false proof', seed, f'line {key[0]}: {key[1]}', source))
    if rng.random() < native:
        stats['native'] += 1
        found.extend(run_native(qedc, rng, funcs, path, seed))
    return stats, found


def run_native(qedc, rng, funcs, path, seed):
    lines, expected = ['import std.str as text;', 'fn main(argc: int, argv: *str) -> int {',
                       '    let which = text.to_int(argv[1]);', '    ' + MAKER], []
    for _ in range(12):
        func = rng.choice(funcs)
        args = arguments(rng, func)
        if not args:
            continue
        body, names, made = [], [], {}
        body += [f'{n} = {v};' for n, v in args.globals.items()]
        for v, (_, ty) in zip(args, func.params):
            if id(v) in made and not isinstance(v, int):
                names.append(made[id(v)])
                continue
            name = f'g{len(body)}'
            if isinstance(v, int):
                names.append(const(v).text if ty == 'int' else f'({v}) as {ty}')
                continue
            if isinstance(v, tuple):
                names.append(f'({v[0]}, {v[1]})')
                continue
            if isinstance(v, P):
                body.append(f'let {name} = P {{ x: {v.x}, y: {v.y} }};')
            elif isinstance(v, Vec):
                body.append(f'let {name} = new_vec<int>();')
                body.extend(f'{name}.push({x});' for x in v)
            elif isinstance(v, Slice):
                body.append(f'let {name} = make int[{len(v)}];')
                body.extend(f'{name}[{i}] = {x};' for i, x in enumerate(v))
            else:
                body.append(f'let {name} = new S {{ a: {v.a}, b: {v.b}, n: P {{ x: {v.n.x}, y: {v.n.y} }}, '
                            f'd: make int[{len(v.d)}] }};')
                body.extend(f'{name}.d[{i}] = {x};' for i, x in enumerate(v.d))
            made[id(v)] = name
            names.append(name)
        shown = [(name, v) for name, v in zip(names, args) if not isinstance(v, (int, tuple, P))]
        run, trap = Run(variables=args.globals), None
        try:
            result = func.call(run, args)
        except Trap as t:
            trap = t.args[0]
        except OutOfFuel:
            continue
        body.append(f'let r = {func.name}({", ".join(names)});')
        body.append('println(r);' if func.ret == 'int' else 'println(r.a, r.b, r.n.x);')
        want = [] if trap else [str(result) if func.ret == 'int' else f'{result.a} {result.b} {result.n.x}']
        # After a trap nothing comes, and what would come may never be true.
        for name, v in shown if not trap else []:
            if isinstance(v, Vec):
                body.append(f'println({name}.len);')
                body.extend(f'println({name}[{i}]);' for i in range(len(v)))
                want.extend(map(str, [len(v), *v]))
            elif isinstance(v, Slice):
                body.append(f'println({name});')
                want.append('[' + ', '.join(map(str, v)) + ']')
            else:
                body.append(f'println({name}.a, {name}.b, {name}.n.x, {name}.n.y, {name}.d);')
                want.append(f'{v.a} {v.b} {v.n.x} {v.n.y} [' + ', '.join(map(str, v.d)) + ']')
        lines.append(f'    if which == {len(expected)} {{')
        lines.extend('        ' + b for b in body)
        lines.append('    }')
        expected.append((trap, want))
    lines += ['    return 0;', '}']
    source, checks = render(funcs, [WRITER] * writable + lines)
    # Imports come first, and the line numbers of the checks move with them.
    source = 'import std.str as text; ' + source.replace('import std.str as text;\n', '')
    path.write_text(source, encoding='utf-8')
    binary_path = path.with_suffix(EXE or '.bin')
    flags = rng.choice([[], [], ['--no-opt'], ['--backend', 'asm'], ['--safe', '--safe-seed', '7']])
    build = subprocess.run([qedc, 'build', path, '--keep-checks', '--json', *flags, '-o', binary_path],
                           capture_output=True, text=True, timeout=120)
    if build.returncode:
        error = json.loads(build.stdout)['errors'][0]
        # The arguments may be shared in a way the memory analysis refuses. The
        # contracts hold for them, so nothing else is wrong with this program.
        if error['code'] in ('E0406', 'E0407'):
            return []
        # `main` is another one than before, and so are the numbers it writes to
        # fields. What the prover knows about their signs may lead it to a
        # counterexample that it did not find before.
        here = refuted_checks(checks, error, path)
        if here and 'E0400' <= error['code'] <= 'E0405':
            bug = doubt(rng, here, error)
            return [(bug[0], seed, bug[1], source)] if bug else []
        return [('build', seed, str(error), source)]
    found = []
    for i, (trap, want) in enumerate(expected):
        try:
            proc = subprocess.run([binary_path, str(i)], capture_output=True, text=True, timeout=20)
        except subprocess.TimeoutExpired:
            found.append(('native', seed, f'{flags} case {i} hangs', source))
            continue
        got = proc.stdout.splitlines()
        violated = 'RUNTIME CONTRACT VIOLATION' in proc.stdout + proc.stderr
        assertion = proc.returncode != 0
        said = proc.stdout + proc.stderr
        known = {'division safety': 'division by zero', 'allocation size': 'negative allocation length',
                 'array bounds': 'array index out of bounds', 'assert': 'a range with a step ends too close'}
        if trap:
            named = trap.cond is not None and trap.cond.text in said
            ok = assertion and (f':{trap.line}' in said or named or known.get(trap.kind, '\0') in said)
        else:
            ok = not assertion and got == want and not violated
        if not ok:
            found.append(('native', seed, f'{flags} case {i}: expected {f"line {trap.line} {trap.kind}" if trap else want}, '
                          f'got {proc.stdout[:300]!r} {proc.stderr[:200]!r} code {proc.returncode}', source))
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--qedc', type=Path, default=ROOT / 'target' / 'release' / ('qedc' + EXE))
    parser.add_argument('--seed', type=int, default=1)
    parser.add_argument('--cases', type=int, default=400)
    parser.add_argument('--native', type=float, default=0.03, help='share of programs that are also built')
    parser.add_argument('--jobs', type=int, default=os.cpu_count())
    parser.add_argument('--show', type=int, default=3, help='failures to print per kind')
    args = parser.parse_args()
    if not args.qedc.is_file():
        parser.error('provide a built --qedc')
    total, found = {}, []
    with tempfile.TemporaryDirectory(prefix='qed-prover-') as root:
        jobs = [(args.qedc.resolve(), args.seed * 1_000_000 + i, args.native, root) for i in range(args.cases)]
        with multiprocessing.Pool(args.jobs) as pool:
            for stats, bugs in pool.imap_unordered(case, jobs, chunksize=8):
                found.extend(bugs)
                for key, n in stats.items():
                    total[key] = total.get(key, 0) + n
    print(' '.join(f'{k}={v}' for k, v in total.items()))
    kinds = {}
    for bug in sorted(found, key=lambda b: len(b[3])):
        kinds.setdefault(bug[0], []).append(bug)
    for kind, bugs in kinds.items():
        print(f'==== {kind}: {len(bugs)}')
        for _, seed, text, source in bugs[:args.show]:
            print(f'-- seed {seed}: {text}\n' + '\n'.join(f'{n:3} {l}' for n, l in enumerate(source.splitlines(), 1)))
    if found:
        raise SystemExit(1)


if __name__ == '__main__':
    main()
