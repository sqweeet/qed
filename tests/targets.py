#!/usr/bin/env python3
"""Assignments with a random target path and a random value. Every program does
the same work twice: once as `target = value;` and once with the value in a
variable first. Both have to leave the same objects, in every mode.

    cargo build --release
    python3 tests/targets.py --cases 40 --seed 7
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
EXE = '.exe' if os.name == 'nt' else ''
MODES = ((), ('--no-opt',), ('--backend', 'asm'), ('--backend', 'asm', '--no-opt'), ('--safe', '--safe-seed', '3'))
PRELUDE = '''import std/os;
import std/vec;
struct C { tag: int; low: i16; }
struct D { m: int; c: C; }
struct E { d: D; name: str; }
struct F { list: D[]; e: E; pair: (int, D); }
enum Pick { One(int), Two(C), Empty }
let g: E = E { d: D { m: 6, c: C { tag: 7, low: 8 } }, name: "g" };
let many: D[] = [D { m: 1, c: C { tag: 2, low: 3 } }, D { m: 4, c: C { tag: 5, low: 6 } }];
fn second(s: C[]) -> C { return s[1]; }
fn choose(n: int) -> Pick { if n > 0 { return Pick.Two(C { tag: n, low: 1 }); } return Pick.One(4 - n); }
fn sum(s: C[]) -> int { let t = 0; for x in s { t += x.tag; } return t; }
fn d_of(n: int) -> D { return D { m: n, c: C { tag: n + 1, low: 5 } }; }
fn e_of(n: int) -> E { return E { d: d_of(n), name: "e" }; }
'''
FRESH = '''    g.d = d_of(6);
    many[0] = d_of(1);
    many[1] = d_of(4);
    let s = [C { tag: 11, low: 12 }, C { tag: 21, low: 22 }, C { tag: 31, low: 32 }];
    let d = d_of(3);
    let e = e_of(9);
    let a = [d_of(10), d_of(20)];
    let rows = [[d_of(30)], [d_of(40), d_of(50)]];
    let t = (d_of(60), 5, (1, d_of(70)));
    let p = new D { m: 80, c: C { tag: 81, low: 82 } };
    let q = new F { list: [d_of(90), d_of(91)], e: e_of(92), pair: (2, d_of(93)) };
    let v = new_vec<D>();
    v.push(d_of(94));
    v.push(d_of(95));
'''
SHOW = '''    println(s, d, e, a, rows);
    println(t.0, t.1, t.2.0, t.2.1, p.m, p.c, g, many);
    println(q.list, q.e, q.pair.0, q.pair.1, v[0], v[1]);
'''
ROOTS = ['d', 'e.d', 'a[{i}]', 'rows[1][{i}]', 't.0', 't.2.1', 'p', 'q.list[{i}]', 'q.e.d', 'q.pair.1', 'g.d',
         'many[{i}]', 'v[{i}]']


class Program:
    def __init__(self, rng):
        self.rng = rng

    def index(self, limit=2):
        at = self.rng.randrange(limit)
        return self.rng.choice((str(at), f'n + {at}', f'{at} - n'))

    def cell(self, depth):
        """A `C`, mostly one that needs temporaries."""
        root = self.rng.choice(ROOTS).format(i=self.index())
        return self.rng.choice((
            f's[{self.index(3)}]', f's[n..][{self.index(3)}]', f's[0..3][1..][{self.index()}]', f'{root}.c',
            f'second(s[{self.rng.randrange(2)}..])', f'a[..][{self.index()}].c', f'd_of({self.number(depth)}).c'))

    def number(self, depth=2):
        rng, i = self.rng, self.index()
        if depth == 0:
            return rng.choice((str(rng.randrange(50)), 'n', 'd.c.tag', 's[n + 1].tag', 'p.m'))
        one = lambda: self.number(depth - 1)
        return rng.choice((
            f'{self.cell(depth - 1)}.tag', f'{self.cell(depth - 1)}.tag', f'({one()} + {one()})', f'({one()} * 3)',
            f'f"{{{self.number(0)}}}abc{{n}}".len', f'(e.name + "xyz").len', f'sum(s[{i}..])', f'({one()}) % 7',
            f'(match {i} {{ 0 => {one()}, _ => {one()} }})',
            f'(if {one()} > {rng.randrange(60)} {{ {one()} }} else {{ {one()} }})',
            f'(match choose({i}) {{ Pick.One(x) => x + {one()}, Pick.Two(c) => c.tag, _ => 0 }})',
            f'[{one()}, {one()}][{i}]', f'({one()}, {one()}).1', f'v[..][{i}].c.tag'))

    def statement(self, at):
        rng = self.rng
        root = rng.choice(ROOTS).format(i=self.index())
        kind = rng.randrange(8)
        if kind == 0:
            target, op, value, ty = f'{root}.c', '=', self.cell(2), 'C'
        elif kind == 1:
            target, op, value, ty = root + '.c.low', rng.choice(('=', '+=', '-=')), f'({self.number()}) as i16', 'i16'
        else:
            target = root + rng.choice(('.c.tag', '.c.tag', '.c.tag', '.m'))
            op, value, ty = rng.choice(('=', '=', '+=', '-=', '*=')), self.number(), 'int'
        return f'    {target} {op} {value};\n', f'    let x{at}: {ty} = {value};\n    {target} {op} x{at};\n'

    def source(self):
        pairs = [self.statement(at) for at in range(12)]
        parts = [f'fn {name}(n: int) {{\n{FRESH}{"".join(pair[at] + SHOW for pair in pairs)}}}\n'
                 for at, name in enumerate(('direct', 'stored'))]
        return PRELUDE + ''.join(parts) + 'fn main() {\n    let n = os.args().len;\n    direct(n);\n    println("--");\n    stored(n);\n}\n'


def case(job):
    qedc, seed, root = job
    path = root / f'case{seed}.qed'
    source = Program(random.Random(seed)).source()
    path.write_text(source, encoding='utf-8')
    first = None
    for flags in MODES:
        done = subprocess.run([qedc, 'run', *flags, path], capture_output=True, text=True, timeout=120)
        direct, _, stored = done.stdout.partition('--\n')
        first = first or stored
        if done.returncode or not stored or direct != stored or stored != first:
            return f'-- seed {seed} {flags}\n{source}\n{done.stdout}{done.stderr}'
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--qedc', type=Path, default=ROOT / 'target' / 'release' / ('qedc' + EXE))
    parser.add_argument('--seed', type=int, default=1)
    parser.add_argument('--cases', type=int, default=40)
    options = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='qed-targets-') as root:
        jobs = [(options.qedc.resolve(), options.seed * 1_000_000 + i, Path(root)) for i in range(options.cases)]
        with ThreadPoolExecutor(os.cpu_count()) as pool:
            found = [text for text in pool.map(case, jobs) if text]
    print(f'{options.cases} programs, {len(found)} wrong')
    if found:
        print(*(text.split('\n', 1)[0] for text in found), sep='\n')
        print(min(found, key=len))
        sys.exit(1)


if __name__ == '__main__':
    main()
