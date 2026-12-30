#!/usr/bin/env python3
"""Compares random arithmetic on every number type with the same program in C.

    cargo build --release
    python3 tests/number_fuzz.py --seed 1 --cases 40

The C program is written here, from the rules of the language, and shares no
code with the backends. Each case runs through both backends, with and without
the optimizer. Operands are parameters, locals and constants, so that the
folding, the register paths and the general code all get their turn.
`--runner` adds a program that is called with the source and prints the output
of one more target.
"""
import argparse
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
EXE = '.exe' if os.name == 'nt' else ''
C_TYPES = {'int': 'int64_t', 'u64': 'uint64_t', 'u32': 'uint32_t', 'i32': 'int32_t', 'u16': 'uint16_t',
           'i16': 'int16_t', 'u8': 'uint8_t', 'i8': 'int8_t'}
EDGES = [0, 1, 2, 3, 7, 10, 63, 64, 255, 256, 65535, 1 << 31, (1 << 32) - 1, 1 << 32, (1 << 53) + 1, (1 << 62),
         (1 << 63) - 1, 1 << 63, (1 << 63) + 1, (1 << 63) + 1025, (1 << 64) - 1025, (1 << 64) - 2, (1 << 64) - 1]
MODES = [[], ['--no-opt'], ['--backend', 'asm'], ['--backend', 'asm', '--no-opt']]
PRELUDE = r'''
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#define ONE(T, S) \
static T add_##S(T a, T b) { return (T)((uint64_t)a + (uint64_t)b); } \
static T sub_##S(T a, T b) { return (T)((uint64_t)a - (uint64_t)b); } \
static T mul_##S(T a, T b) { return (T)((uint64_t)a * (uint64_t)b); } \
static T div_##S(T a, T b) { return (T)-1 < 0 && b == (T)-1 ? (T)(0 - (uint64_t)a) : (T)(a / b); } \
static T mod_##S(T a, T b) { return (T)-1 < 0 && b == (T)-1 ? 0 : (T)(a % b); } \
static T of_float_##S(double x) { \
    double low = (T)-1 < 0 ? -0x1p63 : 0, high = (T)-1 < 0 || sizeof(T) < 8 ? 0x1p63 : 0x1p64; \
    if (x != x) return 0; \
    if (sizeof(T) < 8) return (T)(x >= 0x1p63 ? INT64_MAX : x <= -0x1p63 ? INT64_MIN : (int64_t)x); \
    return x <= low ? (T)((T)-1 < 0 ? INT64_MIN : 0) : x >= high ? (T)((T)-1 < 0 ? INT64_MAX : -1) : (T)x; \
}
ONE(int64_t, int) ONE(uint64_t, u64) ONE(uint32_t, u32) ONE(int32_t, i32)
ONE(uint16_t, u16) ONE(int16_t, i16) ONE(uint8_t, u8) ONE(int8_t, i8)
static void truth(int b) { fputs(b ? "true" : "false", stdout); }
'''


def width(ty):
    return 64 if ty == 'int' else int(ty[1:])


def wrap(ty, n):
    size = width(ty)
    n %= 1 << size
    return n - (1 << size) if ty[0] == 'i' and n >> (size - 1) else n


class Gen:
    """Expressions as pairs of QED and C text."""

    def __init__(self, rng):
        self.rng = rng
        self.scope = []

    def number(self, ty):
        n = self.rng.choice(EDGES) if self.rng.random() < 0.7 else self.rng.getrandbits(self.rng.randint(1, 64))
        return wrap(ty, n if self.rng.random() < 0.8 else -n)

    def literal(self, ty, n=None):
        n = self.number(ty) if n is None else n
        c = f'(({C_TYPES[ty]}){n % (1 << 64)}u)' if ty == 'u64' else \
            f'(({C_TYPES[ty]})({n + 1 if n < 0 else n}LL{" - 1" if n < 0 else ""}))'
        qed = f'({n + 1} - 1)' if n < 0 else str(n)
        return (qed if ty == 'int' else f'({qed} as {ty})'), c

    def leaf(self, ty):
        names = [v for v in self.scope if v[1] == ty]
        if names and self.rng.random() < 0.75:
            name = self.rng.choice(names)[0]
            return name, name
        return self.literal(ty)

    def type(self):
        return self.rng.choice(['u64'] * 6 + list(C_TYPES))

    def expr(self, ty, depth):
        rng = self.rng
        if depth == 0 or rng.random() < 0.12:
            return self.leaf(ty)
        kind = rng.random()
        if kind < 0.18:
            other = self.type()
            q, c = self.expr(other, depth - 1)
            return f'({q} as {ty})', f'(({C_TYPES[ty]}){c})'
        if kind < 0.24:
            q, c = self.real(depth - 1)
            return f'({q} as {ty})', f'of_float_{ty}({c})'
        if kind < 0.30:
            q, c = self.expr(ty, depth - 1)
            return f'(~{q})', f'(({C_TYPES[ty]})~{c})'
        if kind < 0.36:
            q, c = self.truth(depth - 1)
            (yes, c_yes), (no, c_no) = self.expr(ty, depth - 1), self.expr(ty, depth - 1)
            return f'(if {q} {{ {yes} }} else {{ {no} }})', f'({c} ? {c_yes} : {c_no})'
        a, c_a = self.expr(ty, depth - 1)
        if kind < 0.50:
            op = rng.choice(['<<', '>>'])
            if rng.random() < 0.5:
                n = rng.randrange(width(ty))
                b, c_b = str(n), str(n)
            else:
                b, c_b = self.expr('int', depth - 1)
                b, c_b = f'({b} & {width(ty) - 1})', f'({c_b} & {width(ty) - 1})'
            b = b if ty == 'int' else f'({b} as {ty})'
            left = f'(uint64_t){c_a}' if op == '<<' else c_a
            return f'({a} {op} {b})', f'(({C_TYPES[ty]})({left} {op} {c_b}))'
        b, c_b = self.expr(ty, depth - 1)
        op = rng.choice(['+', '-', '*', '/', '%', '&', '|', '^'])
        if op in '/%':
            if rng.random() < 0.5:
                b, c_b = self.literal(ty, self.number(ty) or 3)
            else:
                b, c_b = f'({b} | {1 if ty == "int" else f"(1 as {ty})"})', f'(({C_TYPES[ty]})({c_b} | 1))'
        if op in '&|^':
            return f'({a} {op} {b})', f'(({C_TYPES[ty]})({c_a} {op} {c_b}))'
        name = {'+': 'add', '-': 'sub', '*': 'mul', '/': 'div', '%': 'mod'}[op]
        return f'({a} {op} {b})', f'{name}_{ty}({c_a}, {c_b})'

    def truth(self, depth):
        ty = self.type()
        (a, c_a), (b, c_b) = self.expr(ty, depth), self.expr(ty, depth)
        op = self.rng.choice(['<', '<=', '>', '>=', '==', '!='])
        q, c = f'({a} {op} {b})', f'({c_a} {op} {c_b})'
        if depth and self.rng.random() < 0.2:
            more, c_more = self.truth(depth - 1)
            op = self.rng.choice(['&&', '||'])
            return f'({q} {op} {more})', f'({c} {op} {c_more})'
        return (f'(!{q})', f'(!{c})') if self.rng.random() < 0.2 else (q, c)

    def real(self, depth):
        q, c = self.expr(self.type(), depth)
        pick = self.rng.random()
        if pick < 0.3:
            return f'({q} as f32 as float)', f'((double)(float){c})'
        if pick < 0.5:
            return f'({q} as float * 1.5)', f'((double){c} * 1.5)'
        if pick < 0.6:
            return f'(0.5 - {q} as float)', f'(0.5 - (double){c})'
        return f'({q} as float)', f'((double){c})'


def program(rng):
    gen = Gen(rng)
    qed, c, calls, c_calls = [], [PRELUDE], [], []
    for index in range(12):
        params = [(f'p{i}', gen.type()) for i in range(rng.randint(1, 4))]
        gen.scope = list(params)
        body, c_body = [], []
        for i in range(rng.randint(0, 3)):
            ty = gen.type()
            q, text = gen.expr(ty, 2)
            body.append(f'    let v{i}: {ty} = {q};')
            c_body.append(f'    {C_TYPES[ty]} v{i} = {text};')
            gen.scope.append((f'v{i}', ty))
        local = [v for v in gen.scope if v[0][0] == 'v']
        if local:
            name, ty = rng.choice(local)
            cond, c_cond = gen.truth(1)
            step, c_step = gen.expr(ty, 2)
            body.append(f'    for i in 0..5 {{ if {cond} {{ {name} ^= {step}; }} else {{ {name} += 1; }} }}')
            c_body.append(f'    for (int i = 0; i < 5; i++) {{ if ({c_cond}) {name} = ({C_TYPES[ty]})({name} ^ {c_step}); '
                          f'else {name} = add_{ty}({name}, 1); }}')
        ty = gen.type()
        result, c_result = gen.expr(ty, 4)
        cond, c_cond = gen.truth(3)
        qed += [f'fn f{index}({", ".join(f"{n}: {t}" for n, t in params)}) -> {ty} {{', *body,
                f'    if {cond} {{ println("yes"); }}', f'    return {result};', '}']
        c += [f'static {C_TYPES[ty]} f{index}({", ".join(f"{C_TYPES[t]} {n}" for n, t in params)}) {{', *c_body,
              f'    if ({c_cond}) puts("yes");', f'    return {c_result};', '}']
        for _ in range(6):
            args = [gen.literal(t) for _, t in params]
            call, c_call = (f'f{index}({", ".join(a[i] for a in args)})' for i in (0, 1))
            shown = '{r} {r:x}' if ty in ('int', 'u64') else '{r}'
            calls.append(f'    {{ let r = {call}; println(f"{shown}"); }}')
            sign = 'PRIi64' if ty[0] == 'i' else 'PRIu64'
            wide = 'int64_t' if ty[0] == 'i' else 'uint64_t'
            hexed = ' printf(" %" PRIx64, (uint64_t)r);' if ty in ('int', 'u64') else ''
            c_calls.append(f'    {{ {C_TYPES[ty]} r = {c_call}; printf("%" {sign}, ({wide})r);{hexed} puts(""); }}')
    return '\n'.join([*qed, 'fn main() {', *calls, '}', '']), '\n'.join([*c, 'int main(void) {', *c_calls, '}', ''])


def output(command):
    done = subprocess.run(command, capture_output=True, text=True, timeout=120)
    return done.stdout if done.returncode == 0 else f'exit {done.returncode}\n{done.stdout}{done.stderr}'


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--seed', type=int, default=1)
    parser.add_argument('--cases', type=int, default=40)
    parser.add_argument('--qedc', default=str(ROOT / 'target' / 'release' / f'qedc{EXE}'))
    parser.add_argument('--cc', default=os.environ.get('CC', 'cc'))
    parser.add_argument('--runner', action='append', default=[])
    options = parser.parse_args()
    with tempfile.TemporaryDirectory() as root:
        root = Path(root)
        for seed in range(options.seed, options.seed + options.cases):
            source, reference = program(random.Random(seed))
            (root / 'main.qed').write_text(source, encoding='utf-8')
            (root / 'main.c').write_text(reference, encoding='utf-8')
            built = root / f'reference{EXE}'
            subprocess.run([options.cc, '-w', '-O0', '-fwrapv', root / 'main.c', '-o', built, '-lm'], check=True)
            want = output([built])
            ways = [[options.qedc, 'run', *mode, root / 'main.qed'] for mode in MODES]
            for way in ways + [[runner, root / 'main.qed'] for runner in options.runner]:
                got = output(way)
                if got != want:
                    lines = list(zip(want.splitlines() + [''], got.splitlines() + ['']))
                    first = next((n for n, (a, b) in enumerate(lines) if a != b), 0)
                    kept = Path(tempfile.gettempdir()) / f'number_fuzz_{seed}'
                    kept.with_suffix('.qed').write_text(source, encoding='utf-8')
                    kept.with_suffix('.c').write_text(reference, encoding='utf-8')
                    print(f'seed {seed}, {way[1:-1] or way[0]}: line {first + 1} is {lines[first][1]!r}, not '
                          f'{lines[first][0]!r} ({kept}.qed)')
                    if 'exit' in got[:5]:
                        print(got[-1500:])
                    return 1
    print(f'{options.cases} programs agree with C')
    return 0


if __name__ == '__main__':
    sys.exit(main())
