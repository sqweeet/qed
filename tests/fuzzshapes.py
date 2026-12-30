"""Statements for `fuzzgen.py` with the shapes of real algorithms: counters that
move together or towards each other, and products of two unknowns."""
from fuzzlang import CMP, MAX, Check, E, If, Loop, Plain, Prove, binary, both, compare, const, quot, wrap


def set_to(name, e):
    return Plain(f'{name} = {e.text};', lambda f: f.__setitem__(name, e.eval(f)))


class Shapes:
    def tight(self, a, b):
        """Compares two values by the limit that the profile has seen. If it is
        not a real one, a later run gets past it."""
        return self.limit(a, b, self.rng.random() < 0.5)

    def twins(self, scope, depth):
        rng = self.rng
        names = [self.name('x') for _ in range(rng.choice([2, 2, 3]))]
        firsts = [const(rng.choice([0, 0, 1, -1])), self.leaf(scope), rng.choice([const(0), self.leaf(scope)])]
        if rng.random() < 0.4:
            firsts[1] = binary('-', firsts[1], const(1))
        out = [Plain(f'let {n} = {e.text};', lambda f, n=n, e=e: f.__setitem__(n, e.eval(f)))
               for n, e in zip(names, firsts)]
        inner = scope + [(n, 'int') for n in names]
        vars_ = [self.var(n) for n in names]
        lo, hi = vars_[:2]
        limit = hi if rng.random() < 0.6 else self.leaf(scope)
        cond = compare(rng.choice(['<', '<', '<=', '!=']), lo, limit)
        if rng.random() < 0.2:
            cond = both(cond, self.test(inner, 0))
        # The middle of the two, as in a binary search.
        middle = E(f'({lo.text} + ({hi.text} - {lo.text}) / 2)',
                   lambda f: wrap(lo.eval(f) + quot(wrap(hi.eval(f) - lo.eval(f)), 2)))

        def change():
            n = rng.randrange(len(names))
            if n < 2 and rng.random() < 0.3:
                extra = rng.choice([0, 0, 1, -1])
                return set_to(names[n], binary('+', middle, const(extra)) if extra else middle)
            up = n != 1 if rng.random() < 0.85 else n == 1
            return set_to(names[n], binary('+' if up else '-', vars_[n], const(rng.choice([1, 1, 1, 2]))))

        def claims(count):
            pick = lambda: rng.choice(vars_ + [self.leaf(scope)])
            return [Prove(self.tight(rng.choice(vars_), rng.choice([pick(), const(0)]))) for _ in range(count)]

        body = claims(2)
        for _ in range(rng.randint(1, 3)):
            shape = rng.random()
            if shape < 0.5:
                body.append(If(self.test(inner), [change()], [change()] if rng.random() < 0.7 else []))
            elif shape < 0.65:
                word = rng.choice(['break', 'continue'])
                body.append(If(self.test(inner), [change(), Plain(word + ';', lambda f, w=word: w)], []))
            elif shape < 0.75 and depth > 1:
                n = rng.randrange(len(names))
                again = both(compare('<', vars_[n], self.leaf(scope)), self.test(inner, 0))
                move = set_to(names[n], binary('+', vars_[n], const(1)))
                body.append(Loop(f'while {again.text}', lambda f: None, again.eval, lambda f: None, [move], []))
            else:
                body.append(change())
        body.extend(claims(1))
        ignore = lambda f: None
        scope.extend((n, 'int') for n in names)
        return out + [Loop(f'while {cond.text}', ignore, cond.eval, ignore, body, [])] + claims(3)

    def grid(self, scope):
        rng = self.rng
        w, h, x, y = (self.leaf(scope) for _ in range(4))
        zero = const(0)
        top = const(rng.choice([10, 1000, 10000, 3037000499, 3037000500, MAX]))
        near = lambda a, b: compare(rng.choice(['<', '<', '<', '<=']), a, b)
        guard = both(both(compare('>=', x, zero), near(x, w)), both(compare('>=', y, zero), near(y, h)))
        if rng.random() < 0.8:
            guard = both(guard, both(compare('<=', w, top), compare('<=', h, top)))
        at = binary('+', binary('*', y, w), x)
        area = binary('*', w, h) if rng.random() < 0.5 else binary('*', h, w)
        row = binary('*', binary('+', y, const(1)), w)
        values = [at, area, row, w, h, x, y, zero, binary('*', x, y), binary('*', y, h), binary('*', w, w)]
        claims = [Prove(compare('<', at, area))]
        for _ in range(4):
            a, b = rng.choice(values[:3]), rng.choice(values)
            claims.append(Prove(self.tight(a, b) if rng.random() < 0.6 else compare(rng.choice(list(CMP)), a, b)))
        rng.shuffle(claims)
        return [If(guard, claims, [])]

    def ratio(self, scope):
        """Quotients, remainders and masks with an unknown on the right."""
        rng = self.rng
        a, b = self.leaf(scope), self.leaf(scope, False)
        fits = compare(rng.choice(['>', '>', '>', '>=', '!=']), b, const(0))
        checks = [Check('division safety'), Check('division safety')]

        def part(i, f):
            x, y = a.eval(f), b.eval(f)
            checks[i](f, y != 0)
            whole = quot(x, y) if y else 0
            return x - whole * y if i else wrap(whole)
        q, r, m = self.name('x'), self.name('x'), self.name('x')
        body = [
            Plain(f'let {q} = {a.text} / {b.text};', lambda f: f.__setitem__(q, part(0, f)), checks[0]),
            Plain(f'let {r} = {a.text} % {b.text};', lambda f: f.__setitem__(r, part(1, f)), checks[1]),
            Plain(f'let {m} = {a.text} & {b.text};', lambda f: f.__setitem__(m, a.eval(f) & b.eval(f))),
        ]
        rest, bits, whole = self.var(r), self.var(m), binary('*', self.var(q), b)
        for _ in range(5):
            one = rng.choice([rest, bits, whole, self.var(q), binary('+', whole, rest), binary('+', rest, b)])
            body.append(Prove(self.tight(one, rng.choice([a, b, const(0), const(0), whole]))))
        guard = both(fits, compare('>=', a, const(0))) if rng.random() < 0.6 else fits
        return [If(guard, body, [])]
