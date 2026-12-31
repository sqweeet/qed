"""Programs for `prover_fuzz.py` whose contracts change something, or only a
copy of it. Straight code decides which: every statement always runs, so a
contract has an effect exactly if one of its writes goes to a place from
outside. `E0411` must refuse those contracts and no others.
"""
import json
import os
import subprocess

WORLD = '''import std.vec;
struct P { x: int; y: int; }
impl P {
    fn up(self) -> bool { self.x += 1; return self.x > 0; }
    fn deep(self) -> bool { return self.me().up(); }
    fn me(self) -> *P { return self; }
    fn see(self) -> bool { return self.x > self.y; }
    fn copied(self) -> bool { let c = P { x: self.x, y: self.y }; return c.up(); }
}
interface Go { fn go(self) -> bool; }
impl Go for P { fn go(self) -> bool { self.y += 1; return self.y > 0; } }
fn twice<T: Go>(v: T) -> bool { let a = v.go(); let b = v.go(); return a && b; }
struct N { s: str; p: P; }
impl N { fn grow(self) -> bool { self.p.x += 1; return self.p.x > 0; } }
struct S { n: P; w: N; t: (int, P); d: int[]; }
struct G<T: Go> { v: T; }
impl<T> G<T> { fn run(self) -> bool { return self.v.go(); } fn at(self) -> *G<T> { return self; } }
fn new_s() -> *S { return new S { n: P { x: 1, y: 1 }, w: N { s: "a", p: P { x: 1, y: 1 } }, t: (1, P { x: 1, y: 1 }), d: [1] }; }
fn new_l() -> *Vec<P> { let l = new_vec<P>(); l.push(P { x: 1, y: 1 }); return l; }
let gp: P = P { x: 1, y: 1 };
let ga: P[] = [P { x: 1, y: 1 }];
'''
TYPES = {'S': '*S', 'A': 'P[]', 'L': '*Vec<P>', 'P': 'P', 'G': '*G<P>', 'N': 'N', 'T': '(int, P)', 'R': '*P'}
FRESH = {'S': 'new_s()', 'A': '[P { x: 1, y: 1 }]', 'L': 'new_l()', 'P': 'P { x: 1, y: 1 }',
         'G': 'new G { v: P { x: 1, y: 1 } }', 'N': 'N { s: "b", p: P { x: 1, y: 1 } }', 'T': '(1, P { x: 1, y: 1 })'}
# The structs `P` that a value holds. All but `R`, which points to one itself.
INSIDE = {'S': ['.n', '.w.p', '.t.1'], 'A': ['[0]'], 'L': ['[0]'], 'P': [''], 'G': ['.v', '.at().v'], 'N': ['.p'],
          'T': ['.1'], 'R': ['']}
BY_VALUE = 'PNT'
SHOWN = ['q.n', 'q.w.p', 'q.t.1', 'a[0]', 'l[0]', 'v', 'g.v', 'm.p', 't.1', 'gp', 'ga[0]']
WORLD_SCOPE = [('q', 'S'), ('a', 'A'), ('l', 'L'), ('v', 'P'), ('g', 'G'), ('m', 'N'), ('t', 'T')]


class Function:
    def __init__(self, name, params, body, writes):
        # `writes` holds the numbers of the parameters it changes, and -1 if
        # it always changes something.
        self.name, self.params, self.body, self.writes = name, params, body, writes


class Effects:
    def __init__(self, rng):
        self.rng, self.funcs = rng, []

    def place(self, scope):
        """A `P` somewhere, and where it is from."""
        if self.rng.random() < 0.05:
            return self.rng.choice(['gp', 'ga[0]']), -1, 'P'
        name, ty, origin = self.rng.choice(scope)
        return name + self.rng.choice(INSIDE[ty]), origin, ty

    def call(self, scope, calm):
        """A condition, and the places from outside that it changes."""
        rng = self.rng
        if self.funcs and rng.random() < 0.45:
            func = rng.choice(self.funcs)
            args, writes = [], {-1} & func.writes
            for i, (_, ty) in enumerate(func.params):
                if ty == 'R':
                    place, origin, _ = self.place(scope)
                    args.append(place + '.me()')
                else:
                    fit = [(n, o) for n, t, o in scope if t == ty]
                    arg, origin = rng.choice(fit) if fit and rng.random() < 0.9 else (FRESH[ty], None)
                    args.append(arg)
                if i in func.writes:
                    writes.add(origin)
            if not calm or not writes - {None}:
                return f'{func.name}({", ".join(args)})', writes - {None}
        text = [(n + '.w' * (t == 'S'), o) for n, t, o in scope if t in 'NS' and not (calm and o is not None)]
        if text and rng.random() < 0.2:
            holder, origin = rng.choice(text)
            return holder + '.grow()', {origin} - {None}
        place, origin, ty = self.place(scope)
        ways = ['.up()', '.up()', '.deep()', '.go()', '.me().up()']
        if calm and origin is not None or rng.random() < 0.35:
            return rng.choice([f'{place}.see()', f'{place}.copied()'] + [f'twice({place})'] * (ty != 'R')), set()
        if ty == 'G' and rng.random() < 0.3:
            return place.split('.')[0] + '.run()', {origin} - {None}
        return place + rng.choice(ways), {origin} - {None}

    def function(self, index):
        rng = self.rng
        params = [(f'p{i}', rng.choice(list(TYPES))) for i in range(rng.randint(1, 3))]
        # A value is a copy: what happens to it stays inside.
        scope = [(n, t, None if t in BY_VALUE else i) for i, (n, t) in enumerate(params)]
        body, writes, calm = [], set(), rng.random() < 0.4
        for i in range(rng.randint(1, 5)):
            if rng.random() < 0.4:
                ty = rng.choice([t for t in TYPES if t != 'R'])
                holds = [n for n, t, _ in scope if t == ty and ty in BY_VALUE]
                holds += [n + '.w' for n, t, _ in scope if t == 'S' and ty == 'N']
                place, _, of = self.place(scope)
                copy = place if ty == 'P' and of != 'R' else rng.choice(holds) if holds else FRESH[ty]
                body.append(f'let c{i} = {copy};')
                scope.append((f'c{i}', ty, None))
            else:
                cond, more = self.call(scope, calm)
                body.append(f'let r{i} = {cond};')
                writes |= more
        body.append('return p0{}.see();'.format(INSIDE[params[0][1]][0]))
        self.funcs.append(Function(f'h{index}', params, body, writes))

    def program(self):
        """The source up to the contract, the contract, and if it may stay."""
        for index in range(self.rng.randint(0, 4)):
            self.function(index)
        out = [WORLD]
        for f in self.funcs:
            params = ', '.join(f'{n}: {TYPES[t]}' for n, t in f.params)
            out.append(f'fn {f.name}({params}) -> bool {{\n    ' + '\n    '.join(f.body) + '\n}\n')
        scope = [(n, t, i) for i, (n, t) in enumerate(WORLD_SCOPE)]
        cond, writes = self.call(scope, self.rng.random() < 0.5)
        return ''.join(out), cond, not writes


def check(qedc, rng, path, seed, run):
    """The bugs of one program. `run` also tries if the contract, as ordinary
    code, changes what this file says it does."""
    source, cond, pure = Effects(rng).program()
    params = ', '.join(f'{n}: {TYPES[t]}' for n, t in WORLD_SCOPE)
    args = ', '.join(n for n, _ in WORLD_SCOPE)
    world = ' '.join(f'let {n} = {FRESH[t]};' for n, t in WORLD_SCOPE)
    kind = rng.choice(['requires', 'ensures', 'invariant', 'prove'])
    claim = f'{cond} || true'
    if kind in ('requires', 'ensures'):
        end = f'fn f({params}) {kind} {claim} {{ }}\nfn main() {{ {world} f({args}); }}\n'
    elif kind == 'prove':
        end = f'fn main() {{ {world} prove({claim}); }}\n'
    else:
        end = f'fn main() {{ {world} let i = 0; while i < 2 invariant {claim} {{ i += 1; }} }}\n'
    path.write_text(source + end, encoding='utf-8')
    proc = subprocess.run([qedc, 'verify', path, '--json'], capture_output=True, text=True, timeout=60)
    data = json.loads(proc.stdout)
    codes = [] if data['ok'] else [e['code'] for e in data['errors']]
    if pure and codes:
        return [('needless refusal', seed, json.dumps(data['errors'][0]), source + end)]
    if not pure and codes != ['E0411']:
        return [('side effect', seed, f'the {kind} changes something, and the errors are {codes}', source + end)]
    if not run:
        return []
    show = 'println(' + ', '.join(f'{p}.x + {p}.y' for p in SHOWN) + ');'
    plain = f'fn main() {{ {world} {show} let done = {cond}; {show} }}\n'
    path.write_text(source + plain, encoding='utf-8')
    binary = path.with_suffix('.exe' if os.name == 'nt' else '.effects')
    build = subprocess.run([qedc, 'build', path, '-o', binary], capture_output=True, text=True, timeout=120)
    if build.returncode:
        return [('build', seed, build.stdout + build.stderr, source + plain)]
    before, after = subprocess.run([binary], capture_output=True, text=True, timeout=20).stdout.splitlines()
    if (before == after) != pure:
        return [('wrong expectation', seed, f'{cond}: {before} and then {after}', source + plain)]
    return []
