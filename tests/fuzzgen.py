"""Generates random functions for `prover_fuzz.py`."""
from fuzzlang import (CMP, INT_OPS, MAX, MIN, WIDTHS, Block, Check, Contract, Defer, E, Func, If, Invariant, Loop,
                      OutOfFuel, P, Plain, Prove, Return, S, Slice, Trap, Vec, binary, both, compare, const, either,
                      narrow, quot, wrap)
from fuzzshapes import Shapes


def need(k):
    if k > 5000:
        raise OutOfFuel
    return max(k, 0)


class Gen(Shapes):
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
        extra = [(n, t) for n, t in scope if t in WIDTHS or t in 'GTV']
        if extra and kind < 0.85:
            n, ty = rng.choice(extra)
            if ty == 'T':
                i = rng.choice([0, 1])
                return E(f'{n}.{i}', lambda f: f[n][i])
            if ty == 'V':
                return E(f'{n}.len', lambda f: len(f[n]))
            if ty == 'G':
                return E(n, lambda f: f.run.globals[n])
            return E(f'({n} as int)', lambda f: wrap(f[n]))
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
        ty = rng.choice(['u8', *WIDTHS])
        return E(f'((({a.text}) as {ty} {op} ({b.text}) as {ty}) as int)',
                 lambda f: wrap(narrow(ty, mul(narrow(ty, a.eval(f)), narrow(ty, b.eval(f))))))

    def unsigned(self, scope, depth=1):
        """A `u64`, whose upper half no `int` can hold."""
        rng, names = self.rng, self.of(scope, 'u64')
        if names and rng.random() < 0.5:
            a = self.var(rng.choice(names))
        elif rng.random() < 0.4:
            n = rng.choice([0, 1, 2, 9, MAX, MAX + 1, MAX + 2, 2 * MAX, 2 * MAX + 1])
            a = E(f'({n} as u64)', lambda f: n)
        else:
            e = self.leaf(scope)
            a = E(f'({e.text} as u64)', lambda f: narrow('u64', e.eval(f)))
        if not depth or rng.random() < 0.4:
            return a
        op = rng.choice('+-*/%><&')
        if op in '+-*&':
            b = self.unsigned(scope, 0)
            fn = {'+': lambda x, y: x + y, '-': lambda x, y: x - y, '*': lambda x, y: x * y, '&': lambda x, y: x & y}[op]
            return E(f'({a.text} {op} {b.text})', lambda f: narrow('u64', fn(a.eval(f), b.eval(f))))
        k = rng.choice([1, 2, 8, 63] if op in '<>' else [1, 2, 3, 10, MAX, MAX + 1, MAX + 2, 2 * MAX + 1])
        fn = {'/': lambda x: x // k, '%': lambda x: x % k, '>': lambda x: x >> k, '<': lambda x: x << k}[op]
        op = 2 * op if op in '<>' else op
        return E(f'({a.text} {op} {k})', lambda f: narrow('u64', fn(a.eval(f))))

    def test(self, scope, depth=1):
        rng, pick = self.rng, self.rng.random()
        if (self.of(scope, 'u64') or rng.random() < 0.1) and rng.random() < 0.5:
            return compare(rng.choice(list(CMP)), self.unsigned(scope), self.unsigned(scope))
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
        return self.tight(self.leaf(scope, False), self.leaf(scope, False))

    def limit(self, a, b, below):
        node = E('', None)
        seen = []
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
        name = self.name({'int': 'x', 'int[]': 'a', 'S': 'p', 'P': 'v', 'bool': 'c', 'T': 't', 'V': 'l'}.get(ty, 'z'))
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
        if rng.random() < 0.16:
            return self.newer(scope)
        if rng.random() < 0.15:
            return rng.choice([lambda: self.grid(scope), lambda: self.ratio(scope), lambda: self.twins(scope, depth)])()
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

    def newer(self, scope):
        """Narrow numbers, variables of the module, tuples and `Vec`."""
        rng, pick = self.rng, self.rng.random()
        small = [(n, t) for n, t in scope if t in WIDTHS]
        shared, pairs, lists = self.of(scope, 'G'), self.of(scope, 'T'), self.of(scope, 'V')
        e = self.number(scope, 1)
        if pick < 0.15:
            ty = rng.choice(WIDTHS)
            return [self.let(scope, ty, E(f'({e.text}) as {ty}', lambda f: narrow(ty, e.eval(f))))]
        if pick < 0.3 and small:
            n, ty = rng.choice(small)
            op, k = rng.choice('+-*'), rng.choice([1, 1, 2, 3, 100])
            fn = INT_OPS[op]
            return [Plain(f'{n} {op}= {k};', lambda f: f.__setitem__(n, narrow(ty, fn(f[n], k))))]
        if pick < 0.45 and shared:
            n = rng.choice(shared)
            return [Plain(f'{n} = {e.text};', lambda f: f.run.globals.__setitem__(n, e.eval(f)))]
        if pick < 0.55 or not lists and pick < 0.7:
            b = self.leaf(scope)
            if pairs and rng.random() < 0.3:
                t, x, y = rng.choice(pairs), self.name('x'), self.name('x')
                scope.extend([(x, 'int'), (y, 'int')])
                return [Plain(f'let ({x}, {y}) = {t};', lambda f: f.update({x: f[t][0], y: f[t][1]}))]
            return [self.let(scope, 'T', E(f'({e.text}, {b.text})', lambda f: (e.eval(f), b.eval(f))))]
        if not lists or pick < 0.6:
            name = self.name('l')
            scope.append((name, 'V'))
            return [Plain(f'let {name} = new_vec<int>();', lambda f: f.__setitem__(name, Vec()))]
        n = rng.choice(lists)
        if pick < 0.72:
            return [Plain(f'{n}.push({e.text});', lambda f: f[n].append(e.eval(f)))]
        if pick < 0.8:
            check = Check('call requires vec.Vec<int>.pop')

            def pop(f):
                check(f, len(f[n]) > 0)
                return f[n].pop()
            name = self.name('x')
            body = Plain(f'let {name} = {n}.pop();', lambda f: f.__setitem__(name, pop(f)), check)
            return [If(E(f'{n}.len > 0', lambda f: len(f[n]) > 0), [body], [])] if rng.random() < 0.7 else [body]
        index = self.leaf(scope)
        guard = both(compare('>=', index, const(0)), E(f'{index.text} < {n}.len', lambda f: index.eval(f) < len(f[n])))
        write = rng.random() < 0.5
        check = Check('call requires vec.Vec<int>.' + ('set' if write else 'get'))

        def at(f):
            i = index.eval(f)
            v = e.eval(f) if write else 0
            check(f, 0 <= i < len(f[n]))
            if write:
                f[n][i] = v
            return f[n][i]
        name = self.name('x')
        if write:
            body = Plain(f'{n}[{index.text}] = {e.text};', lambda f: (at(f), None)[1], check)
        else:
            body = Plain(f'let {name} = {n}[{index.text}];', lambda f: f.__setitem__(name, at(f)), check)
        return [If(guard, [body], [])] if rng.random() < 0.6 else [body]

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
        if ty in WIDTHS and not names:
            e = self.number(scope, 1)
            return E(f'({e.text}) as {ty}', lambda f: narrow(ty, e.eval(f)))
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
        types = ['int'] + [rng.choice(['int', 'int', 'int[]', 'S', 'S', 'P', 'V', 'T', rng.choice(WIDTHS)]) for _ in range(rng.randint(0, 3))]
        params = [(self.name({'int': 'n', 'int[]': 's', 'S': 'q', 'P': 'w', 'V': 'l', 'T': 't'}.get(t, 'z')), t) for t in types]
        ret = 'S' if 'S' in types and rng.random() < 0.25 else 'int'
        self.func = func = Func(f'f{index}', params, ret)
        for _ in range(rng.choice([0, 1, 1, 2])):
            func.requires.append(Contract(rng.choice([
                lambda: compare(rng.choice(['>=', '>']), self.leaf(params, False), const(rng.choice([0, 0, 1, -1]))),
                lambda: compare(rng.choice(['<=', '<']), self.leaf(params, False), const(rng.choice([10, 1000, MAX]))),
                lambda: compare(rng.choice(['<', '<=']), self.leaf(params, False), self.leaf(params, False)),
            ])()))
        scope = params + [('g0', 'G'), ('g1', 'G')]
        result = [] if ret == 'S' else [('result', 'int')]
        func.ensures = [Contract(self.claim(params + result)) for _ in range(3)]
        body = self.block(scope, 3, 7, 'top')
        tail = list(scope)
        body = [s for s in body]
        body.extend(Prove(self.claim(tail)) for _ in range(2))
        body.append(self.give_back(tail))
        func.body = Block(body)
        return func, self.pending
