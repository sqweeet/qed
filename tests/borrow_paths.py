#!/usr/bin/env python3
"""Random programs about copied pointers. Requires macOS or Linux, cc and a built qedc.

    cargo build --release
    python3 tests/borrow_paths.py --cases 600 --seed 1

A string is borrowed by an object, often by one that has no owner because it was
created inside a plain field. A pointer to it then travels through locals,
fields, slices, vectors, maps, enums, tuples, closures, module variables and
functions, until the owner of the string replaces it and somebody reads the old
one. The compiler has to reject that read. A rejected line is removed and the
rest is tried again. What is accepted runs under tests/ownership_guard.c with
and without overwriting freed memory, and must print the same text both times.
With --owners, a program may only go wrong if its report counts an unchecked free.
"""
import argparse
import collections
import concurrent.futures
from pathlib import Path
import random
import re
import subprocess
import tempfile

from ownership import MODES, PRELOAD, ROOT, build_guard, run

PRELUDE = '''import std.vec { Vec, new_vec };
import std.map { Map, new_map };
struct C { own s: str; }
struct E { t: str; n: *E; }
struct B { it: *E; two: *E; }
struct V { e: *E; q: int; }
struct W { e: *E; f: *E; b: *B; v: V; }
struct O { own w: *W; own es: *E[]; }
struct Q<T> { v: T; }
enum K { None, One(*E), Many(*W) }
interface G { fn give(self, to: *W); fn first(self) -> *E; }
impl G for W { fn give(self, to: *W) { to.e = self.e; } fn first(self) -> *E { return self.f; } }
let g: *W = new W { e: null, f: null, b: null, v: V { e: null, q: 0 } };
fn grow(c: *C) { c.s = c.s + "1"; }
fn show(e: *E) { if e == null { println("null"); return; } println(e.t); if e.n != null { println(e.n.t); } }
fn empty() -> *W { return new W { e: null, f: null, b: null, v: V { e: null, q: 0 } }; }
fn made(s: str) -> *E { return new E { t: s, n: null }; }
fn born(c: *C) -> *E { let w = empty(); w.e = new E { t: c.s, n: null }; return w.e; }
fn hung(c: *C) -> *W { let w = empty(); w.f = new E { t: c.s, n: null }; w.e = w.f; return w; }
fn both(e: *E) -> *B { return new B { it: e, two: e }; }
fn moved(c: *C, w: *W) -> *W { let r = empty(); r.e = w.e; grow(c); return r; }
fn same<T>(x: T) -> T { return x; }
fn put<T>(q: *Q<T>, x: T) { q.v = x; }
fn first(w: *W) -> *E { return w.e; }
fn pair(w: *W) -> (*E, int) { return (w.f, 1); }
fn set_e(w: *W, e: *E) { w.e = e; }
fn set_n(w: *W, e: *E) { if w.e != null { w.e.n = e; } }
fn pass(to: *W, from: *W) { to.e = from.e; }
fn pass_f(to: *W, from: *W) { set_e(to, from.f); }
fn both_go(c: *C, to: *W, from: *W) { to.e = from.e; grow(c); }
fn go_after(c: *C, to: *W, from: *W) { let e = from.f; grow(c); to.f = e; }
fn trade(a: *W, b: *W) { (a.e, b.e) = (b.e, a.e); }
fn trade_let(a: *W, b: *W) { let t = a.e; a.e = b.f; b.f = t; }
fn trade_go(c: *C, a: *W, b: *W) { (a.v.e, b.e) = (b.e, a.v.e); grow(c); }
fn swap(w: *W) { if w.b != null { w.e = w.b.it; } }
fn sink(w: *W) { if w.b != null { w.b.two = w.e; } }
fn slot(w: *W) { w.v.e = w.f; w.f = w.v.e; }
fn end(own e: *E) {}
fn eat(own w: *W, to: *W) { to.f = w.e; }
fn keep(w: *W) { g.e = w.e; }
fn has(k: K) -> *E { match k { K.One(e) => { return e; } K.Many(w) => { return w.e; } _ => { return null; } } }
'''
FIRST = PRELUDE.count('\n') + 1
END = 'reached the end'


class Program:
    def __init__(self, rng, owners=False):
        self.rng, self.count, self.lines, self.tuples = rng, 0, [], owners
        self.scope = collections.defaultdict(list)
        self.owners = [self.new('c', 'C', f'new C {{ s: f"c{{{i}}}" }}') for i in range(rng.randint(1, 2))]
        for _ in range(rng.randint(1, 3)):
            self.new('w', 'W', self.holder())
        for _ in range(rng.randint(2, 7)):
            self.lines.append(self.step(0))
        # The read that matters: something is replaced, everything is shown.
        self.lines.append(f'grow({rng.choice(self.owners)});')
        for _ in range(rng.randint(1, 3)):
            self.lines.append(f'show({self.node(use=True)});')

    def name(self, prefix):
        self.count += 1
        return f'{prefix}{self.count}'

    def new(self, prefix, kind, value):
        name = self.name(prefix)
        self.lines.append(f'let {name} = {value};')
        self.scope[kind].append(name)
        return name

    def text(self):
        return f'{self.rng.choice(self.owners)}.s' if self.rng.random() < 0.7 else '"lit"'

    def fresh(self, depth=0):
        """An object that nobody owns, wherever it goes."""
        inner = self.fresh(depth + 1) if self.rng.random() < 0.25 and depth < 2 else 'null'
        return self.rng.choice((f'new E {{ t: {self.text()}, n: {inner} }}',) * 3 + (f'born({self.rng.choice(self.owners)})', f'made({self.text()})'))

    def holder(self):
        rng = self.rng
        some = lambda: rng.choice((self.fresh(), 'null', 'null', self.node() if self.scope['W'] else 'null'))
        roll = rng.random()
        if roll < 0.15:
            return 'empty()'
        if roll < 0.25:
            return f'hung({rng.choice(self.owners)})'
        twin = self.new('e', 'E', self.fresh()) if rng.random() < 0.3 else None
        box = f'new B {{ it: {twin or some()}, two: {twin or some()} }}' if rng.random() < 0.6 else 'null'
        return f'new W {{ e: {some()}, f: {some()}, b: {box}, v: V {{ e: {some()}, q: 1 }} }}'

    def object(self):
        """A W somewhere."""
        rng, scope = self.rng, self.scope
        options = scope['W'] * 3 + [f'{o}.w' for o in scope['O']] + [f'{v}.get(0)' for v in scope['Vec']] + ['g']
        options += [f'{m}["a"]' for m in scope['Map']]
        return rng.choice(options)

    def node(self, use=False):
        """A pointer to an E, read from a random place."""
        rng, scope = self.rng, self.scope
        w = self.object()
        options = [f'{w}.e', f'{w}.e', f'{w}.f', f'{w}.v.e', f'first({w})', f'{w}.first()', f'same({w}.e)']
        options += [f'pair({w}).0'] if self.tuples else []
        options += scope['E'] * 2
        options += [f'{s}[{rng.randrange(2)}]' for s in scope['Slice']] + [f'{t}.0' for t in scope['Tuple']]
        options += [f'{o}.es[0]' for o in scope['O']] + [f'{v}.e' for v in scope['V']] + [f'{q}.v' for q in scope['Q']]
        options += [f'has({k})' for k in scope['K']] + [f'{f}()' for f in scope['Fn']] + [f'{b}.{rng.choice(("it", "two"))}' for b in scope['B']]
        return rng.choice(options)

    def step(self, depth):
        rng, scope = self.rng, self.scope
        if depth == 0 and rng.random() < 0.08:
            # Two objects share a third one, which gets its borrow afterwards.
            w, to = self.object(), self.object()
            self.lines += [f'{w}.e = made("shared");', rng.choice((f'{to}.{rng.choice("ef")} = {w}.e;', f'pass({to}, {w});', f'keep({w});'))]
            return rng.choice((f'if {w}.e != null {{ {w}.e.n = {self.node()}; }}', f'set_n({w}, {self.node()});', f'set_n({w}, {self.fresh()});'))
        if depth == 0 and rng.random() < 0.08:
            # The borrow ends first. Then the object that has it goes elsewhere.
            e, w = self.new('e', 'E', self.fresh()), self.object()
            self.lines += [f'{w}.e = made("late");', f'grow({rng.choice(self.owners)});']
            return rng.choice((f'if {w}.e != null {{ {w}.e.n = {e}; }}', f'set_n({w}, {e});', f'{w}.f = {e};', f'set_e({w}, {e});'))
        if depth == 0 and rng.random() < 0.12:
            # A callee moves a borrow between two objects around its end.
            c, w, to = rng.choice(self.owners), self.holder(), self.new('w', 'W', rng.choice(('empty()', self.holder())))
            w = self.new('w', 'W', w)
            self.lines.append(f'{w}.{rng.choice(("e", "f"))} = new E {{ t: {c}.s, n: null }};')
            call, read = rng.choice((
                (f'both_go({c}, {to}, {w});', f'{to}.e'), (f'go_after({c}, {to}, {w});', f'{to}.f'),
                (f'trade_go({c}, {to}, {w});', f'{to}.v.e'), (f'trade({to}, {w});', f'{to}.e'), (f'trade_let({to}, {w});', f'{to}.e'),
                (f'({w}.e, {to}.f) = ({to}.f, {w}.e);', f'{to}.f')))
            self.lines += [call] + [f'grow({c});'] * rng.randint(0, 1)
            return f'show({read});'
        if depth == 0 and rng.random() < 0.45:
            kind, value = rng.choice((
                ('E', lambda: self.node()), ('E', lambda: self.node()), ('E', lambda: self.fresh()), ('W', lambda: self.holder()),
                ('W', lambda: rng.choice(scope['W'])), ('W', lambda: f'moved({rng.choice(self.owners)}, {self.object()})'), ('B', lambda: f'new B {{ it: {self.node()}, two: null }}'), ('B', lambda: f'both({self.node()})'),
                ('Slice', lambda: f'[{self.node()}, {self.node()}]'), *[('Tuple', lambda: f'({self.node()}, 1)')] * self.tuples,
                ('V', lambda: rng.choice((f'V {{ e: {self.node()}, q: 2 }}', f'{self.object()}.v'))),
                ('Q', lambda: f'new Q<*E> {{ v: {self.node()} }}'), ('K', lambda: f'K.One({self.node()})'), ('K', lambda: f'K.Many({self.holder()})'),
                ('O', lambda: f'new O {{ w: {rng.choice((self.holder(), rng.choice(scope["W"])))}, es: [{self.node()}] }}'),
                ('Vec', lambda: 'new_vec<*W>()'), ('Map', lambda: 'new_map<str, *W>()'),
                ('Fn', lambda: f'fn() -> *E {{ return {self.node()}; }}'),
            ))
            name = self.new(kind.lower() + 'x', kind, value())
            fill = {'Vec': f'{name}.push(', 'Map': f'{name}.insert("a", '}.get(kind)
            return f'{fill}{rng.choice((self.holder(), rng.choice(scope["W"])))});' if fill else self.step(1)
        w, e = self.object(), self.node()
        options = [f'{w}.{rng.choice(("e", "f", "v.e"))} = {e};'] * 5
        options += [f'set_e({w}, {e});', f'set_n({w}, {e});', f'pass({w}, {self.object()});', f'pass_f({w}, {self.object()});', f'swap({w});', f'swap({w});',
                    f'sink({w});', f'slot({w});', f'keep({w});', f'{w}.give({self.object()});', f'{w}.f = {self.fresh()};', f'eat({w}, {self.object()});',
                    f'show({e});', f'grow({rng.choice(self.owners)});', f'{w}.b = both({e});']
        # A callee moves pointers between two objects, perhaps before or after
        # the end of the borrow.
        c, other = rng.choice(self.owners), self.object()
        options += [f'both_go({c}, {w}, {other});', f'go_after({c}, {w}, {other});', f'trade({w}, {other});', f'trade_let({w}, {other});',
                    f'trade_go({c}, {w}, {other});', f'({w}.e, {other}.f) = ({other}.f, {w}.e);']
        if self.tuples:
            # Plain pointers that are freed or get an owner.
            options += [f'free({w}.{rng.choice("ef")});', f'end({e});', f'let {self.name("t")} = ({e}, 1);']
        options += [f'{s}[1] = {e};' for s in scope['Slice']] + [f'put({q}, {e});' for q in scope['Q']]
        options += [f'{x} = {e};' for x in scope['E']] + [f'{o}.w = {self.holder()};' for o in scope['O']]
        if depth < 2:
            f = self.name('f')
            options += [f'if {self.owners[0]}.s.len > {rng.randrange(4)} {{ {self.step(2)} }}', f'for i in 0..2 {{ {self.step(2)} }}',
                        f'let {f} = fn() {{ {self.step(2)} }}; {f}();', f'if {self.owners[0]}.s != "" {{ let t = {self.holder()}; {w}.e = t.{rng.choice("ef")}; }}']
        return rng.choice(options)

    def render(self):
        body = '\n'.join(f'    {line}' for line in self.lines)
        return f'{PRELUDE}fn main() {{\n{body}\n    println("{END}");\n}}\n'


def accepted(qedc, program, entry, binary, flags, codes):
    """Removes rejected lines until the program compiles. Returns the source,
    and whether the report counts a free that the compiler did not check."""
    while program.lines:
        source = program.render()
        entry.write_text(source)
        built = run([qedc, 'build', entry, *flags, '-o', binary])
        if built.returncode == 0:
            found = re.search(rb'(\d+) unchecked free', built.stderr)
            # One is in `pair`, which this program may not call.
            idle = not any('pair(' in line for line in program.lines)
            return source, found is not None and int(found.group(1)) > idle
        text = (built.stdout + built.stderr).decode()
        code, line = re.search(r'error\[(E\d+)\]', text), re.search(r'\.qed:(\d+):', text)
        at = int(line.group(1)) - FIRST - 1 if line else -1
        if 'panicked at' in text or not code or not 0 <= at < len(program.lines):
            raise AssertionError(f'compiler failure\n{text}\n{source}')
        codes[code.group(1)] += 1
        gone = program.lines.pop(at)
        name = re.match(r'let (\w+) = ', gone)
        if name:
            program.lines = [line for line in program.lines if not re.search(rf'\b{name.group(1)}\b', line)]
    return None, False


def check(qedc, guard, folder, seed, codes, owners=False):
    program = Program(random.Random(seed), owners)
    entry, binary = folder / f'b{seed}.qed', folder / f'b{seed}'
    source, counted = accepted(qedc, program, entry, binary, MODES[seed % len(MODES)], codes)
    if source is None:
        return 'dropped'
    keep = run([binary], **{PRELOAD: str(guard)}, GUARD_KEEP='1')
    wipe = run([binary], **{PRELOAD: str(guard)})
    counts = re.search(rb'guard leaked=(-?\d+) double=(\d+) foreign=(\d+)', wipe.stderr)
    fault = re.search(rb'guard fault=(\d+)', wipe.stderr)
    same = (keep.stdout, keep.returncode) == (wipe.stdout, wipe.returncode)
    bad_frees = counts and counts.group(2, 3) != (b'0', b'0')
    crashed = int(fault.group(1)) >= 4096 if fault else not counts
    if not same or bad_frees or crashed:
        if owners and counted:
            return 'wrong, but counted'
        raise AssertionError(f'seed {seed}: same output {same}, {wipe.stderr[-200:]!r}, status {wipe.returncode}\n{source}')
    entry.unlink()
    binary.unlink()
    return 'null pointer' if fault else 'clean' if END.encode() in wipe.stdout else 'stopped by a check'


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--qedc', type=Path, default=ROOT / 'target/release/qedc')
    parser.add_argument('--seed', type=int, default=1)
    parser.add_argument('--cases', type=int, default=200)
    parser.add_argument('--jobs', type=int, default=4)
    parser.add_argument('--owners', action='store_true', help='also free pointers from plain fields and give them to owners. The compiler does not check that, but it has to count it')
    parser.add_argument('--brief', action='store_true', help='print only the seeds that fail')
    args = parser.parse_args()
    codes, results, failed = collections.Counter(), collections.Counter(), []
    with tempfile.TemporaryDirectory(dir=ROOT / 'target') as temp:
        folder = Path(temp)
        guard = build_guard(folder)

        def one(seed):
            try:
                return check(args.qedc.resolve(), guard, folder, seed, codes, args.owners)
            except (AssertionError, subprocess.TimeoutExpired) as error:
                failed.append(seed)
                if not args.brief:
                    print(f'{error}\n', flush=True)
                return 'FAILED'
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as workers:
            results.update(workers.map(one, range(args.seed, args.seed + args.cases)))
    print('Programs:', dict(results))
    print('Rejected lines:', dict(codes.most_common()))
    print('Failed seeds:', sorted(failed)) if failed else None
    raise SystemExit(bool(failed))


if __name__ == '__main__':
    main()
