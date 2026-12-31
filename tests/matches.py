#!/usr/bin/env python3
"""Random `match`es whose patterns look inside: enums in enums, tuples, numbers,
text. The values hold numbers that are no variants too. A small model says which
arm has to run, or that no arm takes the value and the program has to stop.
Strict mode has to refuse a match that can get such a value from zeroed memory,
and has to accept it where every enum holds a variant.

    cargo build --release
    python3 tests/matches.py --cases 200 --seed 7

Such numbers come from casts, from C behind `...`, or through a cast of a
pointer to a struct that holds another pointer (--no-borders: only casts).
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
MODES = ((), ('--no-opt',), ('--backend', 'c'), ('--backend', 'c', '--no-opt'), ('--safe', '--safe-seed', '3'))
STOPPED = 'not one of the variants'
# Zero is a variant of `A`, so zeroed memory holds only variants of it.
PLAIN = {'A': {'A0': 0, 'A1': 1, 'A2': 2}, 'P': {'P0': 1, 'P1': 2, 'P2': 9}}
PRELUDE = '''enum A { A0, A1, A2 }
enum P { P0 = 1, P1, P2 = 9 }
enum W { X(A), Y((P, int)), Z, V(str) }
const FOUR = 4;
const TEXT = "s1";
const YES = true;
const FIRST: A = A.A0;
const LAST: P = P.P2;
struct Zero { a: A; p: P; }
'''
# What C writes behind `...`, and what a cast of the pointer around it shows.
BORDERS = '''extern fn put(n: i32, ...) -> int;
struct Raw { at: *int; }
struct HoldA { at: *A; }
struct HoldP { at: *P; }
fn a_dots(n: int) -> A { let s = [A.A0]; put(1, s.ptr, n); return s[0]; }
fn p_dots(n: int) -> P { let s = [P.P0]; put(1, s.ptr, n); return s[0]; }
fn a_hold(n: int) -> A { let m = new int[1]; m[0] = n; let r = new Raw { at: m }; let h = r as ptr as *HoldA; return h.at[0]; }
fn p_hold(n: int) -> P { let m = new int[1]; m[0] = n; let r = new Raw { at: m }; let h = r as ptr as *HoldP; return h.at[0]; }
'''
PUT = '''#include <stdarg.h>
#include <stdint.h>
int64_t put(int n, ...) {
    va_list args;
    va_start(args, n);
    int64_t *at = va_arg(args, int64_t *);
    *at = va_arg(args, int64_t);
    va_end(args);
    return n;
}
'''
# A constant compares wherever its value does.
CONSTS = {'4': 'FOUR', '"s1"': 'TEXT', 'true': 'YES', 'A.A0': 'FIRST', 'P.P2': 'LAST'}
OWN = {'W': (('W.X', 'A'), ('W.Y', ('tuple', 'P', 'int')), ('W.Z', None), ('W.V', 'str'))}


def text_of(ty):
    if isinstance(ty, str):
        return ty
    parts = ', '.join(map(text_of, ty[1:]))
    return f'({parts})' if ty[0] == 'tuple' else f'{ty[0]}<{parts}>'


def variants(ty):
    """Name and payload of the variants, for an enum with payloads."""
    if ty in OWN:
        return OWN[ty]
    if isinstance(ty, tuple) and ty[0] == 'Option':
        return (('None', None), ('Some', ty[1]))
    if isinstance(ty, tuple) and ty[0] == 'Result':
        return (('Ok', ty[1]), ('Err', ty[2]))
    return None


class Program:
    def __init__(self, rng, borders=False):
        self.rng = rng
        # One source for a program: a cast to an enum makes its matches check.
        self.source = rng.choice(('', '_dots', '_hold')) if borders else ''
        self.type = self.some_type(3, True)
        self.arms = self.split(None, self.type, 4)
        self.names = 0

    def some_type(self, depth, whole=False):
        rng = self.rng
        if depth == 0 or not whole and rng.random() < 0.35:
            return rng.choice(('A', 'P', 'P', 'int', 'str', 'bool'))
        inner = lambda: self.some_type(depth - 1)
        return rng.choice((
            lambda: ('Option', inner()), lambda: ('Result', inner(), inner()), lambda: ('Result', inner(), 'str'),
            lambda: ('tuple', inner(), inner()), lambda: 'W'))()

    # A pattern is None for all values, ('value', x), ('or', x, y),
    # ('variant', name, inner) or ('tuple', patterns).
    def split(self, pattern, ty, depth):
        """Patterns that take every value together, each of them some value."""
        rng = self.rng
        if depth == 0 or rng.random() < 0.12:
            return [None]
        if ty in PLAIN:
            names = rng.sample(list(PLAIN[ty]), 3)
            if rng.random() < 0.25:
                return [('or', names[0], names[1]), ('value', names[2])][::rng.choice((1, -1))]
            kept = rng.choice((1, 2, 3, 3, 3))
            return [('value', name) for name in names[:kept]] + [None] * (kept < 3 or rng.random() < 0.2)
        if ty == 'bool':
            return [('value', value) for value in rng.sample(('true', 'false'), 2)]
        if ty == 'int':
            return [('value', '4'), ('range', 1, 7), None][rng.randrange(3):]
        if ty == 'str':
            return [('value', '"s1"'), None][rng.randrange(2):]
        if isinstance(ty, tuple) and ty[0] == 'tuple':
            rows = [()]
            for part in ty[1:]:
                rows = [row + (one,) for row in rows for one in self.split(None, part, depth - 1)]
            return [('tuple', row) for row in rows]
        out = []
        for name, payload in rng.sample(variants(ty), len(variants(ty))):
            out += [('variant', name, one) for one in (self.split(None, payload, depth - 1) if payload else ['none'])]
        if len(out) > 2 and rng.random() < 0.2:
            out = out[:rng.randrange(1, len(out))] + [None]
        return out

    def value(self, ty, odd):
        """A value as the program writes it, and as the model sees it."""
        rng = self.rng
        if ty in PLAIN:
            if rng.random() < odd:
                number = rng.choice((3, 7, -1, 100))
                return f'{ty.lower()}{self.source}({number})', number
            name = rng.choice(list(PLAIN[ty]))
            return f'{ty}.{name}', PLAIN[ty][name]
        if ty == 'int':
            number = rng.randrange(-1, 9)
            return str(number), number
        if ty == 'bool':
            truth = rng.choice(('true', 'false'))
            return truth, truth
        if ty == 'str':
            text = f'"s{rng.randrange(3)}"'
            return text, text
        if isinstance(ty, tuple) and ty[0] == 'tuple':
            parts = [self.value(part, odd) for part in ty[1:]]
            return '(' + ', '.join(p[0] for p in parts) + ')', tuple(p[1] for p in parts)
        name, payload = rng.choice(variants(ty))
        if not payload:
            return name, (name, None)
        text, seen = self.value(payload, odd)
        return f'{name}({text})', (name, seen)

    def show(self, pattern, ty, names):
        if pattern is None or pattern == 'none':
            if ty in ('int', 'str', 'bool') and pattern is None and self.rng.random() < 0.7:
                names.append(f'n{len(names)}')
                return names[-1]
            return '_'
        kind = pattern[0]
        if kind == 'value':
            value = f'{ty}.{pattern[1]}' if ty in PLAIN else pattern[1]
            return CONSTS.get(value, value) if self.rng.random() < 0.4 else value
        if kind == 'or':
            return f'{ty}.{pattern[1]} | {ty}.{pattern[2]}'
        if kind == 'range':
            return f'{pattern[1]}..={pattern[2]}'
        if kind == 'tuple':
            return '(' + ', '.join(self.show(p, t, names) for p, t in zip(pattern[1], ty[1:])) + ')'
        payload = dict(variants(ty))[pattern[1]]
        return f'{pattern[1]}({self.show(pattern[2], payload, names)})' if payload else pattern[1]

    def render(self, values, zeroed=None):
        rng, arms, self.printed = self.rng, [], []
        as_value = rng.random() < 0.5
        for i, arm in enumerate(self.arms):
            names = []
            pattern = self.show(arm, self.type, names)
            self.printed.append(bool(names))
            text = f'f"arm {i}' + ''.join(f' {{{name}}}' for name in names) + '"'
            arms.append(f'        {pattern} => ' + (f'{text},' if as_value else f'{{ println({text}); }}'))
        body = '\n'.join(arms)
        match = f'match v {{\n{body}\n    }}'
        body = f'    println({match});' if as_value else f'    {match}'
        whole = text_of(self.type)
        calls = [f'    if k == {i} {{ let v: {whole} = {text}; f(v); }}' for i, (text, _) in enumerate(values)]
        casts = 'fn a(n: int) -> A { return n as A; }\nfn p(n: int) -> P { return n as P; }\n'
        main = '\n'.join(calls)
        if self.source:
            casts = BORDERS if self.source in main else ''
        if zeroed:
            # `make` of an enum without a zero would make the matches check.
            make = 'let z = make Zero[2]; ' if 'z[1]' in zeroed else ''
            borders = '' if make else BORDERS
            return f'{PRELUDE}{borders}fn f(v: {whole}) {{\n{body}\n}}\nfn main() {{ {make}let v: {whole} = {zeroed}; f(v); }}\n'
        return (f'{PRELUDE}{casts}fn f(v: {whole}) {{\n{body}\n}}\n'
                f'fn main(argc: int, argv: *str) -> int {{\n    let k = argc - 1;\n{main}\n    return 0;\n}}\n')


def takes(pattern, value, ty):
    if pattern is None or pattern == 'none':
        return True
    kind = pattern[0]
    if kind in ('value', 'or'):
        options = pattern[1:]
        return value in [PLAIN[ty][name] for name in options] if ty in PLAIN else str(value) == options[0]
    if kind == 'range':
        return pattern[1] <= value <= pattern[2]
    if kind == 'tuple':
        return all(takes(p, v, t) for p, v, t in zip(pattern[1], value, ty[1:]))
    return pattern[1] == value[0] and takes(pattern[2], value[1], dict(variants(ty))[pattern[1]])


def leaves(pattern, value, ty):
    """The numbers and texts that the names of the pattern may show."""
    if pattern is None:
        return [str(value).strip('"')] if ty in ('int', 'str', 'bool') else []
    if pattern[0] == 'tuple':
        return [x for p, v, t in zip(pattern[1], value, ty[1:]) for x in leaves(p, v, t)]
    if pattern[0] == 'variant' and pattern[2] != 'none':
        return leaves(pattern[2], value[1], dict(variants(ty))[pattern[1]])
    return []


def zero_of(program, ty, source=None):
    """A value whose plain enums come from zeroed memory, or from a border."""
    rng = program.rng
    if ty in PLAIN:
        return (f'{ty.lower()}{source}(77)', 77) if source else (f'z[1].{ty.lower()}', 0)
    if isinstance(ty, tuple) and ty[0] == 'tuple':
        parts = [zero_of(program, part, source) for part in ty[1:]]
        return '(' + ', '.join(p[0] for p in parts) + ')', tuple(p[1] for p in parts)
    if variants(ty):
        name, payload = rng.choice(variants(ty))
        if not payload:
            return name, (name, None)
        text, seen = zero_of(program, payload, source)
        return f'{name}({text})', (name, seen)
    return program.value(ty, 0)


def run(*command):
    done = subprocess.run([str(part) for part in command], capture_output=True, timeout=120)
    return done.returncode, (done.stdout + done.stderr).decode(errors='replace').replace('\r\n', '\n')


def check(qedc, folder, seed, borders):
    """What went wrong, or None. Also how many values stopped a program."""
    program = Program(random.Random(seed), borders)
    entry, binary = folder / f'm{seed}.qed', folder / f'm{seed}{EXE}'
    taken = lambda seen: next((i for i, arm in enumerate(program.arms) if takes(arm, seen, program.type)), None)
    values = [program.value(program.type, 0.4) for _ in range(8)]
    source = program.render(values)
    entry.write_text(source)
    stops = 0
    flags = MODES[seed % len(MODES)]
    natives = []
    if borders:
        natives = [folder / f'm{seed}.c']
        natives[0].write_text(PUT)
    code, out = run(qedc, 'build', entry, *natives, *flags, '-o', binary)
    if code:
        return f'seed {seed}: {out}\n{source}', 0
    for k, (_, seen) in enumerate(values):
        code, out = run(binary, *['x'] * k)
        arm = taken(seen)
        stops += arm is None
        if arm is None:
            right = code != 0 and STOPPED in out and 'arm ' not in out
        else:
            shown = out.split()
            right = code == 0 and shown[:2] == ['arm', str(arm)]
            right = right and set(shown[2:]) <= set(leaves(program.arms[arm], seen, program.type))
        if not right:
            return f'seed {seed} {flags}, value {k}: wanted arm {arm}, got {code} {out}\n{source}', stops
    binary.unlink()

    # Every enum holds a variant: nothing to prove and nothing to check.
    source = program.render([program.value(program.type, 0) for _ in range(3)])
    source = '\n'.join(line for line in source.split('\n') if ' as ' not in line)
    entry.write_text(source)
    code, out = run(qedc, 'verify', entry, '--strict')
    if code or ' 0 runtime-checked' not in out:
        return f'seed {seed}, strict with variants only: {out}\n{source}', stops
    for origin in (None, '_dots', '_hold') if borders else (None,):
        text, seen = zero_of(program, program.type, origin)
        source = program.render([], text)
        entry.write_text(source)
        code, out = run(qedc, 'verify', entry, '--strict')
        if taken(seen) is None and (code == 0 or 'E0319' not in out) or code and 'E0319' not in out:
            return f'seed {seed}, strict with {origin or "zeroed memory"}: {out}\n{source}', stops
    for native in natives:
        native.unlink()
    entry.unlink()
    return None, stops


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--qedc', type=Path, default=ROOT / 'target/release' / f'qedc{EXE}')
    parser.add_argument('--cases', type=int, default=200)
    parser.add_argument('--seed', type=int, default=1)
    parser.add_argument('--jobs', type=int, default=4)
    parser.add_argument('--borders', action=argparse.BooleanOptionalAction, default=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(args.jobs) as pool:
        seeds = range(args.seed, args.seed + args.cases)
        results = list(pool.map(lambda seed: check(args.qedc.resolve(), Path(folder), seed, args.borders), seeds))
    wrong = [problem for problem, _ in results if problem]
    for problem in wrong[:5]:
        print(problem)
    print(f'{args.cases} programs, {sum(stops for _, stops in results)} values without an arm, {len(wrong)} wrong')
    sys.exit(bool(wrong))


if __name__ == '__main__':
    main()
