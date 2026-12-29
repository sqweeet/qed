#!/usr/bin/env python3
"""Compares the verdicts of the prover with real executions of random programs.

    cargo build --release
    python3 tests/prover_fuzz.py --seed 1 --cases 2000
    python3 tests/prover_fuzz.py --cases 2000 --native 0.1

Three things are bugs: a check that fails although every visit was reported as
proven, a check that runs although the prover never visited it, and a
counterexample that does not make its check fail. `--native` also builds that
share of the programs with `--keep-checks` and compares their output.
"""
import argparse
import json
import multiprocessing
import os
from pathlib import Path
import random
import subprocess
import tempfile

from fuzzlang import (CMP, MAX, MIN, OutOfFuel, P, S, Block, Check, Contract, Defer, E, Func, If, Invariant, Loop,
                      Plain, Prove, Return, Run, Slice, Trap, binary, both, compare, const, either, quot, wrap)

ROOT = Path(__file__).resolve().parents[1]
EXE = '.exe' if os.name == 'nt' else ''
# The prover may know that a field is never negative, from all writes to it in
# the program. Half of the programs let anyone write anything, the others get
# structs without negative numbers.
WRITER = 'fn outside(s: *S, n: int) { s.a = n; s.b = n; s.n.x = n; s.n.y = n; }'
MAKER = 'let made = new S { a: 0, b: 0, n: P { x: 0, y: 0 }, d: make int[0] };'
writable = True

STRUCTS = ['struct P { x: int; y: int; }', 'struct S { a: int; b: int; n: P; d: int[]; }']


class Gen:
    def __init__(self, rng):
        self.rng, self.count, self.funcs = rng, 0, []

    def name(self, kind):
        self.count += 1
        return f'{kind}{self.count}'

    # ---- expressions ----

    def of(self, scope, ty):
        return [n for n, t in scope if t == ty]

    def var(self, name):
        return E(name, lambda f: f[name])

    def leaf(self, scope, consts=True):
        rng = self.rng
        kind = rng.random()
        if consts and kind < 0.22:
            return const(rng.choice([0, 1, 2, 3, 5, 8, -1, -3, 16, 100, rng.randint(-20, 40)]))
        if consts and kind < 0.24:
            return const(rng.choice([MAX, MIN + 1, 1 << 31, -(1 << 32), 3037000499, MAX - 1, 1 << 62]))
        slices, structs, values = self.of(scope, 'int[]'), self.of(scope, 'S'), self.of(scope, 'P')
        if slices and kind < 0.36:
            n = rng.choice(slices)
            return E(f'{n}.len', lambda f: len(f[n]))
        if structs and kind < 0.58:
            n = rng.choice(structs)
            return rng.choice([
                lambda: E(f'{n}.a', lambda f: f[n].a), lambda: E(f'{n}.b', lambda f: f[n].b),
                lambda: E(f'{n}.n.x', lambda f: f[n].n.x), lambda: E(f'{n}.d.len', lambda f: len(f[n].d))])()
        if values and kind < 0.68:
            n = rng.choice(values)
            return rng.choice([lambda: E(f'{n}.x', lambda f: f[n].x), lambda: E(f'{n}.y', lambda f: f[n].y)])()
        ints = self.of(scope, 'int')
        return self.var(rng.choice(ints)) if ints else const(rng.randint(-5, 9))

    def number(self, scope, depth=2):
        rng = self.rng
        if depth == 0 or rng.random() < 0.35:
            return self.leaf(scope)
        a, pick = self.number(scope, depth - 1), rng.random()
        if pick < 0.6:
            return binary(rng.choice('+--+*'), a, self.number(scope, depth - 1))
        if pick < 0.68:
            return binary(rng.choice('&|^'), a, self.number(scope, depth - 1))
        k = rng.choice([1, 2, 3, 4, 7, 10, 16, -1, -2])
        if pick < 0.76:
            return E(f'({a.text} / {const(k).text})', lambda f: wrap(quot(a.eval(f), k)))
        if pick < 0.86:
            return E(f'({a.text} % {const(k).text})', lambda f: a.eval(f) - quot(a.eval(f), k) * k)
        if pick < 0.90:
            by = rng.choice([1, 2, 3, 8, 63])
            return rng.choice([
                lambda: E(f'({a.text} << {by})', lambda f: wrap(a.eval(f) << by)),
                lambda: E(f'({a.text} >> {by})', lambda f: a.eval(f) >> by)])()
        if pick < 0.94:
            return E(f'(-{a.text})', lambda f: wrap(-a.eval(f)))
        if pick < 0.96:
            return E(f'(~{a.text})', lambda f: ~a.eval(f))
        b, op = self.number(scope, 0), rng.choice('+-*')
        mul = {'+': lambda x, y: x + y, '-': lambda x, y: x - y, '*': lambda x, y: x * y}[op]
        return E(f'((({a.text}) as u8 {op} ({b.text}) as u8) as int)',
                 lambda f: mul(a.eval(f) & 255, b.eval(f) & 255) & 255)

    def test(self, scope, depth=1):
        rng, pick = self.rng, self.rng.random()
        bools = self.of(scope, 'bool')
        if bools and pick < 0.12:
            n = rng.choice(bools)
            return rng.choice([lambda: self.var(n), lambda: E(f'!{n}', lambda f: not f[n])])()
        if depth and pick < 0.35:
            return rng.choice([both, either])(self.test(scope, 0), self.test(scope, 0))
        return compare(rng.choice(['<', '<=', '>', '>=', '==', '!=']), self.number(scope, 1), self.leaf(scope))

    def claim(self, scope):
        """Something that might be true, for the profile to filter."""
        rng, pick = self.rng, self.rng.random()
        if pick < 0.25:
            return compare(rng.choice(['>=', '<=']), self.leaf(scope, False), const(rng.choice([0, 0, 0, 1, 10, 100, MAX])))
        if pick < 0.45:
            return compare(rng.choice(list(CMP)), self.leaf(scope, False), self.leaf(scope, False))
        if pick < 0.6:
            return compare(rng.choice(['==', '<=', '>=']), self.number(scope, 1), self.leaf(scope))
        if pick < 0.75:
            return either(self.test(scope, 0), self.test(scope, 0))
        if pick < 0.85:
            return both(self.test(scope, 0), self.test(scope, 0))
        if pick < 0.93:
            return compare('==', self.number(scope, 2), self.number(scope, 2))
        return self.learned(scope)

    def learned(self, scope):
        a, b = self.leaf(scope, False), self.leaf(scope, False)
        node = E('', None)
        seen, below = [], self.rng.random() < 0.5
        node.text = None

        def watch(f):
            seen.append(a.eval(f) - b.eval(f))
            return True

        def settle():
            k = (max(seen) if below else min(seen)) if seen else 0
            fixed = compare('<=' if below else '>=', a, binary('+', b, const(k if MIN < k <= MAX else 0)))
            node.text, node.eval = fixed.text, fixed.eval
        node.eval = watch
        self.pending.append(settle)
        return node

    # ---- statements ----

    def block(self, scope, depth, size, loop=None):
        inner, out = list(scope), []
        for _ in range(self.rng.randint(1, size)):
            out.extend(self.stmt(inner, depth, loop))
        return out

    def let(self, scope, ty, value, check=None, before=None):
        name = self.name({'int': 'x', 'int[]': 'a', 'S': 'p', 'P': 'v', 'bool': 'c'}[ty])
        scope.append((name, ty))

        def run(f):
            if before:
                before(f)
            val = value.eval(f)
            f[name] = val.copy() if ty == 'P' else val
        return Plain(f'let {name} = {value.text};', run, check)

    def stmt(self, scope, depth, loop):
        rng, pick = self.rng, self.rng.random()
        ints = [n for n in self.of(scope, 'int') if n not in self.fixed]
        slices, structs, values = self.of(scope, 'int[]'), self.of(scope, 'S'), self.of(scope, 'P')
        if pick < 0.13:
            return [self.let(scope, 'int', self.number(scope))]
        if pick < 0.27 and ints:
            n, e = rng.choice(ints), self.number(scope)
            if rng.random() < 0.6:
                k = const(rng.choice([1, 1, 1, 2, 3, -1, 5]))
                op = rng.choice(['+', '+', '-'])
                e = binary(op, self.var(n), k)
                return [Plain(f'{n} {op}= {k.text};', lambda f: f.__setitem__(n, e.eval(f)))]
            return [Plain(f'{n} = {e.text};', lambda f: f.__setitem__(n, e.eval(f)))]
        if pick < 0.36 and (slices or structs):
            return self.element(scope, slices, structs)
        if pick < 0.44 and structs:
            return [self.field(scope, rng.choice(structs))]
        if pick < 0.47 and values:
            n, k, e = rng.choice(values), rng.choice('xy'), self.number(scope)
            return [Plain(f'{n}.{k} = {e.text};', lambda f: setattr(f[n], k, e.eval(f)))]
        if pick < 0.51:
            return [self.fresh_value(scope, values, structs)]
        if pick < 0.55:
            return [self.fresh_pointer(scope, structs, slices)]
        if pick < 0.58:
            return [self.division(scope)]
        if pick < 0.70:
            return [Prove(self.claim(scope)) for _ in range(3)]
        if pick < 0.72:
            return [Prove(self.test(scope), 'assert')]
        if pick < 0.75 and self.funcs:
            return self.call(scope)
        if pick < 0.77:
            cond = self.test(scope)
            return [self.let(scope, 'bool', cond)]
        if pick < 0.79 and structs and depth:
            return [Defer(self.field(scope, rng.choice(structs), simple=True))]
        if pick < 0.81 and loop and loop != 'top':
            word = rng.choice(['break', 'continue'])
            return [If(self.test(scope), [Plain(word + ';', lambda f: word)], [])]
        if pick < 0.83:
            return [If(self.test(scope), [self.give_back(scope)], [])]
        if depth == 0:
            return [self.let(scope, 'int', self.number(scope))]
        if pick < 0.91:
            cond = self.test(scope)
            other = self.block(scope, depth - 1, 3, loop) if rng.random() < 0.5 else []
            return [If(cond, self.block(scope, depth - 1, 3, loop), other)]
        return self.loop(scope, depth)

    def element(self, scope, slices, structs):
        rng = self.rng
        if structs and (not slices or rng.random() < 0.3):
            n = rng.choice(structs)
            base = E(f'{n}.d', lambda f: f[n].d)
        else:
            base = self.var(rng.choice(slices))
        index = self.leaf(scope) if rng.random() < 0.6 else self.number(scope, 1)
        check = Check('array bounds')

        def at(f):
            i, a = index.eval(f), base.eval(f)
            check(f, 0 <= i < len(a))
            return a, i
        guard = both(compare('>=', index, const(0)), E(f'{index.text} < {base.text}.len',
                                                       lambda f: index.eval(f) < len(base.eval(f))))
        if rng.random() < 0.5:
            load = E(f'{base.text}[{index.text}]', lambda f: (lambda p: p[0][p[1]])(at(f)))
            if rng.random() < 0.5:
                name = self.name('x')
                init = Plain(f'let {name} = 0;', lambda f: f.__setitem__(name, 0))
                body = Plain(f'{name} = {load.text};', lambda f: f.__setitem__(name, load.eval(f)), check)
                scope.append((name, 'int'))
                return [init, If(guard, [body], [])]
            return [self.let(scope, 'int', load, check)]
        value = self.number(scope, 1)

        def store(f):
            i, v = index.eval(f), value.eval(f)
            a = base.eval(f)
            check(f, 0 <= i < len(a))
            a[i] = v
        body = Plain(f'{base.text}[{index.text}] = {value.text};', store, check)
        return [If(guard, [body], [])] if rng.random() < 0.6 else [body]

    def field(self, scope, n, simple=False):
        rng = self.rng
        kind = rng.random()
        if kind < 0.2 and not simple:
            size = self.leaf(scope)
            check = Check('allocation size')

            def grow(f):
                k = size.eval(f)
                check(f, k >= 0)
                f[n].d = Slice([0] * need(k))
            return Plain(f'{n}.d = make int[{size.text}];', grow, check)
        values = self.of(scope, 'P')
        if kind < 0.3 and values and not simple:
            v = rng.choice(values)
            return Plain(f'{n}.n = {v};', lambda f: f[n].n.set(f[v]))
        e = self.number(scope, 1)
        if kind < 0.5:
            return Plain(f'{n}.n.x = {e.text};', lambda f: setattr(f[n].n, 'x', e.eval(f)))
        k = rng.choice('ab')
        return Plain(f'{n}.{k} = {e.text};', lambda f: setattr(f[n], k, e.eval(f)))

    def fresh_value(self, scope, values, structs):
        rng, pick = self.rng, self.rng.random()
        if values and pick < 0.3:
            return self.let(scope, 'P', self.var(rng.choice(values)))
        if len(values) > 1 and pick < 0.5:
            a, b = rng.sample(values, 2)
            return Plain(f'{a} = {b};', lambda f: f[a].set(f[b]))
        if structs and pick < 0.7:
            n = rng.choice(structs)
            return self.let(scope, 'P', E(f'{n}.n', lambda f: f[n].n))
        x, y = self.leaf(scope), self.leaf(scope)
        return self.let(scope, 'P', E(f'P {{ x: {x.text}, y: {y.text} }}', lambda f: P(x.eval(f), y.eval(f))))

    def fresh_pointer(self, scope, structs, slices):
        rng, pick = self.rng, self.rng.random()
        if len(structs) > 1 and pick < 0.35:
            a, b = rng.sample(structs, 2)
            return Plain(f'{a} = {b};', lambda f: f.__setitem__(a, f[b]))
        if structs and pick < 0.6:
            return self.let(scope, 'S', self.var(rng.choice(structs)))
        if pick < 0.75:
            size, check = self.leaf(scope), Check('allocation size')

            def make(f):
                k = size.eval(f)
                check(f, k >= 0)
                return Slice([0] * need(k))
            return self.let(scope, 'int[]', E(f'make int[{size.text}]', make), check)
        if slices and pick < 0.85:
            return self.let(scope, 'int[]', self.var(rng.choice(slices)))
        a, b, n = self.leaf(scope), self.leaf(scope), rng.randint(0, 4)
        text = f'new S {{ a: {a.text}, b: {b.text}, n: P {{ x: {b.text}, y: 0 }}, d: make int[{n}] }}'
        return self.let(scope, 'S', E(text, lambda f: S(a.eval(f), b.eval(f), P(b.eval(f), 0), Slice([0] * n))))

    def division(self, scope):
        a, b, op = self.number(scope, 1), self.number(scope, 1), self.rng.choice('/%')
        check = Check('division safety')

        def run(f):
            x, y = a.eval(f), b.eval(f)
            check(f, y != 0)
            if y == 0:
                raise Trap(check)
            return wrap(quot(x, y)) if op == '/' else x - quot(x, y) * y
        # A constant divisor inside of an operand has an obligation as well.
        if '/' in a.text + b.text or '%' in a.text + b.text:
            return self.let(scope, 'int', a)
        return self.let(scope, 'int', E(f'{a.text} {op} {b.text}', run), check)

    def argument(self, scope, ty):
        names = self.of(scope, ty)
        if ty == 'int':
            return self.number(scope, 1)
        return self.var(self.rng.choice(names)) if names else None

    def call(self, scope):
        func = self.rng.choice(self.funcs)
        args = [self.argument(scope, ty) for _, ty in func.params]
        if None in args:
            return [self.let(scope, 'int', self.number(scope))]
        check = Check(f'call requires {func.name}') if func.requires else None

        def run(f):
            f.run.fuel -= 20
            vals = [a.eval(f) for a in args]
            vals = [v.copy() if isinstance(v, P) else v for v in vals]
            if check:
                check(f, func.accepts(vals))
            elif f.run.fuel < 0:
                raise OutOfFuel
            return func.call(f.run, vals)
        text = f'{func.name}({", ".join(a.text for a in args)})'
        return [self.let(scope, func.ret, E(text, run), check)]

    def give_back(self, scope):
        if self.func.ret == 'S':
            structs = self.of(scope, 'S')
            return Return(self.func, self.var(self.rng.choice(structs)))
        return Return(self.func, self.number(scope, 1))

    def loop(self, scope, depth):
        rng = self.rng
        inner = list(scope)
        out = []
        ignore = lambda f: None
        if rng.random() < 0.5:
            i = self.name('i')
            lo, hi = self.leaf(scope), self.leaf(scope)
            inner.append((i, 'int'))
            self.fixed.add(i)
            shape = rng.random()
            k = rng.choice([1, 1, 2, 3])
            step = f' step {k}' if k > 1 else ''
            end = i + '!end'
            if shape < 0.7:
                text = f'for {i} in {lo.text}..{hi.text}{step}'

                def start(f):
                    f[i], f[end] = lo.eval(f), hi.eval(f)
                    if f[end] > MAX - (k - 1):
                        raise Trap(Check('assert'))
                more = lambda f: f[i] < f[end]
                # The assertion above never lets the counter wrap.
                move = lambda f: f.__setitem__(i, min(f[i] + k, f[end]) if k > 1 else f[i] + 1)
            else:
                lo, hi, k = const(rng.randint(0, 3)), const(rng.randint(2, 9)), 1
                text = f'for {i} in {lo.text}..={hi.text}'

                def start(f):
                    f[i], f[end] = lo.eval(f), hi.eval(f)
                more = lambda f: f[i] <= f[end]
                move = lambda f: f.__setitem__(i, f[i] + 1)
            invariants = [Invariant(self.claim(inner if k == 1 and shape < 0.7 else scope)) for _ in range(3)]
            if k > 1 or shape >= 0.7:
                # What the counter holds after the last turn is not specified.
                pass
            return out + [Loop(text, start, more, move, self.block(inner, depth - 1, 4, 'for'), invariants)]
        n = self.name('x')
        first = const(rng.choice([0, 0, 0, 1, 10, 5]))
        out.append(Plain(f'let {n} = {first.text};', lambda f: f.__setitem__(n, first.eval(f))))
        scope.append((n, 'int'))
        inner.append((n, 'int'))
        up = first.text != '10'
        limit = self.leaf(scope)
        cond = compare(rng.choice(['<', '<=', '!=']) if up else rng.choice(['>', '>=']), self.var(n), limit)
        if rng.random() < 0.3:
            cond = both(cond, self.test(inner, 0))
        k = rng.choice([1, 1, 1, 2, 3])
        delta = binary('+' if up else '-', self.var(n), const(k))
        move = Plain(f'{n} = {delta.text};', lambda f: f.__setitem__(n, delta.eval(f)))
        body = self.block(inner, depth - 1, 4, 'while')
        body.insert(rng.choice([0, len(body), len(body), len(body)]), move)
        invariants = [Invariant(self.claim(inner)) for _ in range(4)]
        return out + [Loop(f'while {cond.text}', ignore, cond.eval, ignore, body, invariants)]

    # ---- functions ----

    def function(self, index):
        rng = self.rng
        self.pending, self.fixed = [], set()
        types = ['int'] + [rng.choice(['int', 'int', 'int[]', 'S', 'S', 'P']) for _ in range(rng.randint(0, 3))]
        params = [(self.name({'int': 'n', 'int[]': 's', 'S': 'q', 'P': 'w'}[t]), t) for t in types]
        ret = 'S' if 'S' in types and rng.random() < 0.25 else 'int'
        self.func = func = Func(f'f{index}', params, ret)
        for _ in range(rng.choice([0, 1, 1, 2])):
            func.requires.append(Contract(rng.choice([
                lambda: compare(rng.choice(['>=', '>']), self.leaf(params, False), const(rng.choice([0, 0, 1, -1]))),
                lambda: compare(rng.choice(['<=', '<']), self.leaf(params, False), const(rng.choice([10, 1000, MAX]))),
                lambda: compare(rng.choice(['<', '<=']), self.leaf(params, False), self.leaf(params, False)),
            ])()))
        scope = list(params)
        result = [] if ret == 'S' else [('result', 'int')]
        func.ensures = [Contract(self.claim(params + result)) for _ in range(3)]
        body = self.block(scope, 3, 7, 'top')
        tail = list(scope)
        body = [s for s in body]
        body.extend(Prove(self.claim(tail)) for _ in range(2))
        body.append(self.give_back(tail))
        func.body = Block(body)
        return func, self.pending


def need(k):
    if k > 5000:
        raise OutOfFuel
    return max(k, 0)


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
    if pool.get(ty) and rng.random() < 0.4:
        return rng.choice(pool[ty])
    if ty == 'int[]':
        made = Slice(value(rng, 'int', pool) for _ in range(rng.choice([0, 1, 2, 3, 6, 20])))
    else:
        made = S(field(rng), field(rng), value(rng, 'P', pool), value(rng, 'int[]', {}))
    pool.setdefault(ty, []).append(made)
    return made


def field(rng):
    made = value(rng, 'int', {})
    return made if writable or made >= 0 else -(made + 1)


def arguments(rng, func, tries=30):
    for _ in range(tries):
        pool = {}
        args = [value(rng, ty, pool) for _, ty in func.params]
        if func.accepts(args):
            return args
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
            seen[id(v)] = Slice(v)
        else:
            return v
        return seen[id(v)]
    return [one(v) for v in args]


def attempt(func, args, profiling=False):
    """The check that stopped the function, if any. 'unknown' if it takes too
    many steps or too much memory to run here."""
    try:
        func.call(Run(profiling), args)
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
        elif ty == 'P':
            args.append(P(number(name + '.x'), number(name + '.y')))
        elif pool.get(ty) and rng.random() < 0.3:
            args.append(rng.choice(pool[ty]))
        else:
            if ty == 'int[]':
                made = cells(name)
            else:
                d = cells(name + '.d')
                made = None if d is None else S(number(name + '.a'), number(name + '.b'),
                                                P(number(name + '.n.x'), number(name + '.n.y')), d)
            if made is None:
                return None
            pool.setdefault(ty, []).append(made)
            args.append(made)
    return args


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


def case(job):
    qedc, seed, native, root = job
    rng = random.Random(seed)
    stats = dict(programs=0, rejected=0, proven=0, runtime=0, refuted=0, runs=0, native=0, slow=0)
    found = []
    global writable
    writable = rng.random() < 0.5
    main = [WRITER] * writable + [f'fn main() {{ {MAKER} }}']
    try:
        funcs = program(rng)
    except RecursionError:
        return stats, found
    path = Path(root) / f'{os.getpid()}.qed'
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
        line, model = error['line'], error.get('counterexample')
        here = [c for (n, _, _), cs in checks.items() if n == line for c in cs]
        # One return may have several postconditions.
        here = [c for c in here if c.cond is not None and f"'{c.cond.text}'" in error['message']] or here
        if not here or not 'E0400' <= error['code'] <= 'E0405' and error['code'] not in ('E0314', 'E0319'):
            stats['rejected'] += 1
            if error['code'] not in ('E0406', 'E0407', 'E0301'):
                found.append(('error', seed, json.dumps(error), source))
            return stats, found
        stats['refuted'] += 1
        func = here[0].func
        if model is None:
            # It fails each time the program gets there, which may be never.
            for c in here:
                c.passed = 0
            for _ in range(200):
                args = arguments(rng, func)
                if args:
                    attempt(func, args)
            if any(c.passed for c in here):
                found.append(('error', seed, json.dumps(error), source))
            if not drop(here[0]):
                stats['rejected'] += 1
                return stats, found
            continue
        ended = False
        for _ in range(60):
            args = from_model(rng, func, model)
            if args and func.accepts(args):
                stop = attempt(func, clone(args))
                if stop in here:
                    break
                ended |= stop != 'unknown'
        else:
            # An array of this size cannot be made here.
            if ended and all(v <= 5000 for k, v in model.items() if k.endswith('.len')):
                found.append(('counterexample', seed, f'line {line}: {error["message"]} {model}', source))
        if not drop(here[0]):
            stats['rejected'] += 1
            return stats, found
    else:
        return stats, found

    stats['programs'] += 1
    verdicts = {}
    for o in data['obligations']:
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
        if key[1] == 'assert':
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
        for v in args:
            if id(v) in made and not isinstance(v, int):
                names.append(made[id(v)])
                continue
            name = f'g{len(body)}'
            if isinstance(v, int):
                names.append(const(v).text)
                continue
            if isinstance(v, P):
                body.append(f'let {name} = P {{ x: {v.x}, y: {v.y} }};')
            elif isinstance(v, Slice):
                body.append(f'let {name} = make int[{len(v)}];')
                body.extend(f'{name}[{i}] = {x};' for i, x in enumerate(v))
            else:
                body.append(f'let {name} = new S {{ a: {v.a}, b: {v.b}, n: P {{ x: {v.n.x}, y: {v.n.y} }}, '
                            f'd: make int[{len(v.d)}] }};')
                body.extend(f'{name}.d[{i}] = {x};' for i, x in enumerate(v.d))
            made[id(v)] = name
            names.append(name)
        shown = [(name, v) for name, v in zip(names, args) if not isinstance(v, (int, P))]
        run, trap = Run(), None
        try:
            result = func.call(run, args)
        except Trap as t:
            trap = t.args[0]
        except OutOfFuel:
            continue
        body.append(f'let r = {func.name}({", ".join(names)});')
        body.append('println(r);' if func.ret == 'int' else 'println(r.a, r.b, r.n.x);')
        want = [] if trap else [str(result) if func.ret == 'int' else f'{result.a} {result.b} {result.n.x}']
        for name, v in shown:
            if isinstance(v, Slice):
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
    source, _ = render(funcs, [WRITER] * writable + lines)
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
        return [('build', seed, str(error), source)]
    found = []
    for i, (trap, want) in enumerate(expected):
        try:
            proc = subprocess.run([binary_path, str(i)], capture_output=True, text=True, timeout=20)
        except subprocess.TimeoutExpired:
            found.append(('native', seed, f'{flags} case {i} hangs', source))
            continue
        got = proc.stdout.splitlines()
        violated = 'RUNTIME CONTRACT VIOLATION' in proc.stdout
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
