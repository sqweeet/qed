"""Random QED programs that Python can run as well.

Every node carries its source text and a closure with its meaning, so the
interpreter shares no code with the compiler. `Trap` names the check that failed.
"""
MIN, MAX = -(1 << 63), (1 << 63) - 1
FUEL = 4000
# What the compiler may spend on a counterexample, and more.
REPLAY_FUEL = 400_000


def wrap(n):
    return (n + (1 << 63)) % (1 << 64) - (1 << 63)


def quot(a, b):
    q = abs(a) // abs(b)
    return -q if (a < 0) != (b < 0) else q


WIDTHS = ['i8', 'i16', 'u16', 'i32', 'u32', 'u64']


def narrow(ty, n):
    size = int(ty[1:])
    n %= 1 << size
    return n - (1 << size) if ty[0] == 'i' and n >> (size - 1) else n


class Trap(Exception):
    pass


class OutOfFuel(Exception):
    pass


class P:
    def __init__(self, x=0, y=0):
        self.x, self.y = x, y

    def copy(self):
        return P(self.x, self.y)

    def set(self, o):
        self.x, self.y = o.x, o.y


class S:
    def __init__(self, a=0, b=0, n=None, d=None):
        self.a, self.b, self.n, self.d = a, b, n or P(), d if d is not None else []


class Slice(list):
    """Has an identity, unlike a tuple, and compares by it."""
    __hash__ = object.__hash__


class Vec(Slice):
    pass


class Check:
    """One obligation: the line it is on and how the report calls it."""
    def __init__(self, kind, cond=None, node=None):
        self.kind, self.cond, self.node = kind, cond, node
        self.line = 0
        self.func = None
        self.passed = self.failed = 0

    def __call__(self, frame, ok):
        frame.run.fuel -= 1
        if frame.run.fuel < 0:
            raise OutOfFuel
        self.passed += ok
        self.failed += not ok
        if not ok and not self.soft(frame):
            raise Trap(self)

    def soft(self, frame):
        # While profiling, a candidate that does not hold only gets counted.
        hard = self.kind in ('array bounds', 'allocation size') or self.kind.startswith('call requires vec.')
        return frame.run.profiling and not hard


class Run:
    def __init__(self, profiling=False, variables=None, fuel=FUEL):
        self.fuel, self.profiling = fuel, profiling
        self.globals = dict(variables or {})


class Frame(dict):
    def __init__(self, run):
        self.run = run


class E:
    """An expression: source text and value. `names` are the locals it reads."""
    __slots__ = ('text', 'eval')

    def __init__(self, text, fn):
        self.text, self.eval = text, fn


INT_OPS = {
    '+': lambda a, b: wrap(a + b), '-': lambda a, b: wrap(a - b), '*': lambda a, b: wrap(a * b),
    '&': lambda a, b: a & b, '|': lambda a, b: a | b, '^': lambda a, b: a ^ b,
}
CMP = {
    '<': lambda a, b: a < b, '<=': lambda a, b: a <= b, '>': lambda a, b: a > b,
    '>=': lambda a, b: a >= b, '==': lambda a, b: a == b, '!=': lambda a, b: a != b,
}


def const(n):
    return E(str(n) if n >= 0 else f'({n})', lambda f: n)


def binary(op, a, b):
    fn, x, y = INT_OPS[op], a.eval, b.eval
    return E(f'({a.text} {op} {b.text})', lambda f: fn(x(f), y(f)))


def compare(op, a, b):
    fn, x, y = CMP[op], a.eval, b.eval
    return E(f'{a.text} {op} {b.text}', lambda f: fn(x(f), y(f)))


def both(a, b):
    return E(f'({a.text}) && ({b.text})', lambda f: a.eval(f) and b.eval(f))


def either(a, b):
    return E(f'({a.text}) || ({b.text})', lambda f: a.eval(f) or b.eval(f))


# A statement returns None, 'break', 'continue' or ('return', value).

class Stmt:
    dead = False

    def lines(self, out, pad):
        raise NotImplementedError


class Plain(Stmt):
    """One line. `check` is the only obligation on it."""
    def __init__(self, text, run, check=None):
        self.text, self.run, self.check = text, run, check
        if check:
            check.node = self

    def lines(self, out, pad):
        out.append((pad + self.text, [self.check] if self.check else []))


class Block:
    def __init__(self, body):
        self.body = body

    def run(self, frame):
        defers, result = [], None
        for s in self.body:
            if s.dead:
                continue
            if isinstance(s, Defer):
                defers.append(s.inner)
                continue
            result = s.run(frame)
            if result:
                break
        for d in reversed(defers):
            d.run(frame)
        return result

    def lines(self, out, pad):
        for s in self.body:
            if not s.dead:
                s.lines(out, pad)


class Defer(Stmt):
    def __init__(self, inner):
        self.inner = inner

    def lines(self, out, pad):
        out.append((pad + 'defer ' + self.inner.text, []))


class Prove(Stmt):
    def __init__(self, cond, word='prove'):
        self.cond, self.word = cond, word
        self.check = Check('prove' if word == 'prove' else 'assert', cond, self)

    def run(self, frame):
        self.check(frame, self.cond.eval(frame))

    def lines(self, out, pad):
        out.append((f'{pad}{self.word}({self.cond.text});', [self.check]))


class If(Stmt):
    def __init__(self, cond, then, other):
        self.cond, self.then, self.other = cond, Block(then), Block(other)

    def run(self, frame):
        return (self.then if self.cond.eval(frame) else self.other).run(frame)

    def lines(self, out, pad):
        out.append((f'{pad}if {self.cond.text} {{', []))
        self.then.lines(out, pad + '    ')
        if self.other.body:
            out.append((pad + '} else {', []))
            self.other.lines(out, pad + '    ')
        out.append((pad + '}', []))


class Invariant:
    def __init__(self, cond):
        self.cond = cond
        self.dead = False
        self.checks = [Check('invariant (entry)', cond, self), Check('invariant (preserved)', cond, self)]


class Loop(Stmt):
    """`head` is the text before the invariants. `start`, `more` and `step`
    are the parts of a `for`."""
    def __init__(self, head, start, more, step, body, invariants):
        self.head, self.start, self.more, self.step = head, start, more, step
        self.body, self.invariants = Block(body), invariants

    def hold(self, frame, i):
        for inv in self.invariants:
            if not inv.dead:
                inv.checks[i](frame, inv.cond.eval(frame))

    def run(self, frame):
        self.start(frame)
        if self.head.startswith('for') and ' step ' not in self.head and not self.more(frame):
            # An empty range without a step never gets to the invariants.
            return None
        self.hold(frame, 0)
        while self.more(frame):
            frame.run.fuel -= 1
            if frame.run.fuel < 0:
                raise OutOfFuel
            result = self.body.run(frame)
            if result == 'break':
                return None
            if result and result != 'continue':
                return result
            self.step(frame)
            self.hold(frame, 1)
        return None

    def lines(self, out, pad):
        out.append((pad + self.head, []))
        for inv in self.invariants:
            if not inv.dead:
                out.append((f'{pad}    invariant {inv.cond.text}', inv.checks))
        out.append((pad + '{', []))
        self.body.lines(out, pad + '    ')
        out.append((pad + '}', []))


class Return(Stmt):
    def __init__(self, func, value):
        self.func, self.value = func, value
        self.checks = None

    def run(self, frame):
        return 'return', self.value.eval(frame), self

    def lines(self, out, pad):
        if self.checks is None:
            self.checks = [Check('ensures', e.cond, e) for e in self.func.ensures]
        live = [c for c in self.checks if not c.node.dead]
        out.append((f'{pad}return {self.value.text};', live))


class Contract:
    def __init__(self, cond):
        self.cond, self.dead = cond, False


class Func:
    def __init__(self, name, params, ret):
        self.name, self.params, self.ret = name, params, ret
        self.requires, self.ensures, self.body = [], [], None

    def call(self, run, args):
        frame = Frame(run)
        for (name, ty), val in zip(self.params, args):
            frame[name] = val.copy() if ty == 'P' else val
        # A postcondition speaks about the arguments, not about parameters.
        entry = {name: frame[name] for name, ty in self.params}
        copies = {name: frame[name].copy() for name, ty in self.params if ty == 'P'}
        signal = self.body.run(frame)
        _, value, site = signal
        post = Frame(run)
        post.update(entry)
        post.update(copies)
        post['result'] = value
        if site.checks is None:
            site.lines([], '')
        for check in site.checks:
            if not check.node.dead:
                check(post, check.cond.eval(post))
        return value

    def accepts(self, args):
        frame = Frame(Run())
        frame.update((name, val) for (name, _), val in zip(self.params, args))
        return all(r.cond.eval(frame) for r in self.requires)

    def lines(self, out):
        names = {'S': '*S', 'V': '*Vec<int>', 'T': '(int, int)'}
        params = ', '.join(f'{n}: {names.get(t, t)}' for n, t in self.params)
        out.append((f'fn {self.name}({params}) -> {names.get(self.ret, self.ret)}', []))
        out.extend((f'    requires {r.cond.text}', []) for r in self.requires)
        out.extend((f'    ensures {e.cond.text}', []) for e in self.ensures if not e.dead)
        out.append(('{', []))
        self.body.lines(out, '    ')
        out.append(('}', []))
