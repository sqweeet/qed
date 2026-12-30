#!/usr/bin/env python3
"""Random programs that reach one block of memory in several ways: as a slice,
through raw pointers of other types, in structs, and as a module variable.

    cargo build --release
    python3 tests/views.py --cases 300 --seed 7

The C backend tells C which memory may overlap. A wrong promise shows as a
different output, so every program runs in five modes that have to agree, with
fresh memory filled with junk where glibc allows it.
"""
import argparse
import concurrent.futures
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
MODES = ((), ('--no-opt',), ('--backend', 'asm'), ('--backend', 'asm', '--no-opt'), ('--safe', '--safe-seed', '3'))
SIZES = {'i8': 1, 'u8': 1, 'i16': 2, 'u16': 2, 'i32': 4, 'u32': 4, 'f32': 4, 'int': 8, 'float': 8}
PRELUDE = '''extern struct C { a: u8; b: i16; c: f32; d: u8; }
struct Q { a: i8; b: u16; c: f32; d: int; }
struct Own { own s: %(t0)s[]; at: ptr; tag: i16; }
let shared: %(t1)s[] = make %(t1)s[16];
fn bits(x: f32) -> int { let b = [x]; return ((b.ptr as ptr) as *i32)[0] as int; }
fn wide(x: float) -> int { let b = [x]; return ((b.ptr as ptr) as *int)[0]; }
'''


class Program:
    def __init__(self, rng):
        self.rng = rng
        self.types = [rng.choice(list(SIZES)) for _ in range(3)]

    def number(self, ty, inner):
        """A value of type `ty`. No NaN: its bits may differ between modes."""
        text = f'({inner}) % {self.rng.choice((7, 100, 251, 30011))}'
        return f'({text}) as {ty}' if ty != 'int' else f'({text})'

    def show(self, ty, place):
        return f'bits({place})' if ty == 'f32' else f'wide({place})' if ty == 'float' else f'{place} as int'

    def whole(self):
        """A type for a view that may read any bits."""
        return self.rng.choice([t for t in SIZES if t not in ('f32', 'float')])

    def statement(self, i):
        """Slices s, t and u have 16 elements of their types, p, q and r look
        at the same memory, c and k are structs."""
        rng = self.rng
        name, ty = rng.choice(list(zip('stu', self.types)))
        at = rng.choice((str(rng.randrange(16)), f'({i} + {rng.randrange(9)}) % 16', f'({i} * {rng.randrange(1, 9)}) % 16'))
        view = self.whole()
        real = rng.choice(('f32', 'float'))
        cell = f'({at}) % {max(1, 16 * SIZES[ty] // SIZES[view])}'
        raw = f'(({name}.ptr as ptr) as *{view})[{cell}]'
        some = rng.choice((f'sum + {i}', f'{i} * 3 + {rng.randrange(99)}', 'sum'))
        return rng.choice((
            lambda: f'{name}[{at}] = {self.number(ty, some)};',
            lambda: f'{name}[{at}] = {self.number(ty, some)};',
            lambda: f'{raw} = {self.number(view, some)};' if ty not in ('f32', 'float') else
                    f'(({name}.ptr as ptr) as *{ty})[{at}] = {self.number(ty, some)};',
            lambda: f'sum = sum * 31 + ({raw} as int);',
            lambda: f'(({name}.ptr as ptr) as *{real})[({at}) % {16 * SIZES[ty] // SIZES[real]}] = {self.number(real, some)};'
                    if ty not in ('f32', 'float') else f'sum += {self.show(ty, f"{name}[{at}]")};',
            lambda: f'sum = sum * 31 + ({self.show(ty, f"{name}[{at}]")});',
            lambda: f'let old{self.fresh()} = {name}[{at}]; {name}[{at}] = {self.number(ty, some)}; '
                    f'sum += {self.show(ty, f"old{self.last}")};',
            lambda: f'shared[{at}] = {self.number(self.types[1], some)}; sum += {self.show(self.types[1], f"t[{at}]")};',
            lambda: f'box.s[{at}] = {self.number(self.types[0], some)}; sum += {self.show(self.types[0], f"s[{at}]")};',
            lambda: f'c[{at}].b = {self.number("i16", some)}; sum += cb[({at}) * 6 + 1] as int; '
                    f'cb[({at}) * 6 + 1] = {self.number("i16", some)}; sum = sum * 3 + c[{at}].b as int;',
            lambda: f'c[{at}] = C {{ a: {self.number("u8", some)}, b: -5, c: 0.5, d: 1 }}; sum += (c.ptr as ptr as *u8)[({at}) * 12 + 1] as int;',
            lambda: f'k[{at}].d = {some}; kb[({at}) * 4 + 3] = {some} + 1; sum += k[{at}].d;',
            lambda: f'let new{self.fresh()} = k[{at}]; k[{at}].b = {self.number("u16", some)}; sum += new{self.last}.b as int - k[{at}].b as int;',
        ))()

    def fresh(self):
        self.last = getattr(self, 'last', 0) + 1
        return self.last

    def text(self):
        rng = self.rng
        names = dict(zip(('t0', 't1', 't2'), self.types))
        head = ', '.join(f'{n}: {t}[]' for n, t in zip('stu', self.types))
        functions, calls = [], []
        for n in range(rng.randrange(2, 5)):
            loops = []
            for _ in range(rng.randrange(1, 4)):
                body = '\n        '.join(self.statement('i') for _ in range(rng.randrange(1, 5)))
                loops.append(f'    for i in 0..{rng.choice((1, 8, 16, 40))} {{\n        {body}\n    }}')
            functions.append(f'fn f{n}({head}, box: *Own, c: C[], cb: *i16, k: Q[], kb: *int) -> int {{\n    let sum = {n};\n'
                             + '\n'.join(loops) + '\n    return sum;\n}')
            calls.append(f'    println(f{n}(box.s, shared, u, box, c, c.ptr as ptr as *i16, k, k.ptr as ptr as *int));')
        # The last view may bring any bits into a float: print numbers as bits.
        ends = '\n'.join(f'    for x in {n} {{ print({self.show(t, "x")}, ""); }} println();'
                         for n, t in zip(('box.s', 'shared', 'u'), self.types))
        return PRELUDE % names + '\n'.join(functions) + f'''
fn main() {{
    let box = new Own {{ s: make {names['t0']}[16], at: null, tag: 3 }};
    let u = make {names['t2']}[16];
    let c = make C[16];
    let k = make Q[16];
''' + '\n'.join(calls * 2) + f'\n{ends}\n    println(box.tag, c, k);\n}}\n'


def check(job):
    qedc, seed, folder = job
    source = Path(folder) / f'v{seed}.qed'
    source.write_text(Program(random.Random(seed)).text())
    env = dict(os.environ, MALLOC_PERTURB_='165')
    first = None
    for n, mode in enumerate(MODES):
        exe = Path(folder) / f'v{seed}_{n}'
        built = subprocess.run([qedc, 'build', source, *mode, '-o', exe], capture_output=True, text=True, timeout=120)
        if built.returncode:
            return seed, f'{mode} does not build:\n{built.stderr[:900]}'
        ran = subprocess.run([exe], capture_output=True, text=True, timeout=20, env=env)
        result = ran.returncode, ran.stdout
        exe.unlink()
        if first is None:
            first = result
        if result != first or ran.returncode:
            return seed, f'{mode} gives {result}\nnot {first}'
    source.unlink()
    return None


def main():
    options = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    options.add_argument('--qedc', default=str(ROOT / 'target/release/qedc'))
    options.add_argument('--cases', type=int, default=200)
    options.add_argument('--seed', type=int, default=1)
    args = options.parse_args()
    folder = tempfile.mkdtemp(prefix='qed_views_')
    jobs = [(args.qedc, args.seed + i, folder) for i in range(args.cases)]
    with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
        failures = [r for r in pool.map(check, jobs) if r]
    for seed, why in failures[:5]:
        print(f'{folder}/v{seed}.qed (seed {seed}): {why}\n')
    print(f'{args.cases - len(failures)} of {args.cases} programs agree in {len(MODES)} modes')
    return bool(failures)


if __name__ == '__main__':
    sys.exit(main())
