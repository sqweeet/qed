#!/usr/bin/env python3
"""Random programs about ownership. Requires macOS or Linux, cc and a built qedc.

    cargo build --release
    python3 tests/ownership.py --cases 1500 --seed 7

The compiler may reject a statement with E0406 to E0410. The statement is then
removed and the rest is tried again. Every accepted program runs twice under
tests/ownership_guard.c, with and without overwriting freed memory. It must
print the same text both times and free everything only once. A program that
reaches the end of `main` must leak nothing. The others have to stop at a check
of QED or at a null pointer of their own: any other crash is a failure.
Every second program also keeps values in variables of the module.
"""
import argparse
import collections
import concurrent.futures
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile

MAC = sys.platform == 'darwin'
PRELOAD = 'DYLD_INSERT_LIBRARIES' if MAC else 'LD_PRELOAD'
ROOT = Path(__file__).resolve().parents[1]
# Default builds keep the memory of freed objects for the next ones. With -g every
# object goes through malloc and free, so the guard can overwrite it.
MODES = ((), ('--no-opt',), ('-g',), ('--safe', '--safe-seed', '5'))

END = 'reached the end'

PRELUDE = '''import std/vec { Vec, new_vec };
import std/option { Option };
import std/result { Result };
import std/map { Map, new_map };
struct Node { val: int; own name: str; own next: *Node; tag: str; peer: *Node; }
struct View { s: str; n: *Node; }
enum Item { Nil, Text(str), Ref(*Node), Num(int) }
struct Box { own node: *Node; own texts: *Vec<str>; words: str[]; }
struct Pane { at: *Node; word: str; hint: str; }
struct Cur { own all: *Vec<*Node>; own first: *Node; at: *Node; word: str; view: View; up: *Vec<*Cur>; own pane: *Pane; }
fn mk(i: int) -> *Node { return new Node { val: i, name: f"n{i}", next: null, tag: "t", peer: null }; }
fn box(i: int) -> *Box { return new Box { node: mk(i), texts: new_vec<str>(), words: ["w", f"w{i}"] }; }
fn show(n: *Node) { if n == null { println("null"); return; } print(n.val, n.name, n.tag, ""); if n.peer != null { print(n.peer.val, ""); } show(n.next); }
fn label(i: int) -> str { if i % 2 == 0 { return "even"; } return f"odd{i}"; }
fn pick(a: str, b: str) -> str { if a.len > b.len { return a; } return b; }
fn bigger(a: *Node, b: *Node) -> *Node { if a == null { return b; } if b == null || a.val > b.val { return a; } return b; }
fn last(n: *Node) -> *Node { let at = n; while at != null && at.next != null { at = at.next; } return at; }
fn find(v: *Vec<*Node>, i: int) -> Option<*Node> { for n in v { if n.val >= i { return Option.Some(n); } } return Option.None; }
fn maybe(i: int) -> Option<*Node> { if i % 3 == 0 { return Option.None; } return Option.Some(mk(i)); }
fn word(i: int) -> Option<str> { if i % 3 == 0 { return Option.None; } return Option.Some(label(i)); }
fn check(i: int) -> Result<int, str> { if i % 2 == 0 { return Result.Ok(i); } return Result.Err(label(i)); }
fn push(b: *Box, i: int) { let n = mk(i); n.next = move b.node; b.node = n; }
fn pop(b: *Box) -> int { if b.node == null { return -1; } let n = move b.node; b.node = move n.next; return n.val; }
fn eat(own n: *Node) -> int { if n == null { return 0; } return n.val; }
fn relabel(n: *Node, s: str) { if n != null { n.name = s; } }
fn tagged(n: *Node, s: str) { if n != null { n.tag = s; } }
fn linked(n: *Node, p: *Node) { if n != null { n.peer = p; } }
fn peer(n: *Node) -> *Node { if n == null { return null; } return n.peer; }
fn adopt(a: *Node, b: *Node) { if a != null && b != null { a.next = b.peer; } }
fn view(s: str, n: *Node) -> View { return View { s: s, n: n }; }
fn use(v: View) { println(v.s); show(v.n); }
fn item(i: int) -> Item { if i == 0 { return Item.Nil; } if i == 1 { return Item.Num(i); } return Item.Text(f"i{i}"); }
fn lend(i: int, n: *Node) -> Item { if i % 2 == 0 { return Item.Ref(n); } return Item.Text(label(i)); }
fn wrap(i: int, n: *Node) -> Option<Item> { if i == 0 { return Option.None; } if i == 1 { return Option.Some(Item.Ref(n)); } return Option.Some(item(i)); }
fn read(i: int) -> Result<Item, *Node> { if i % 3 == 0 { return Result.Err(mk(i)); } if i > 3 { return read(i - 2); } return Result.Ok(item(i)); }
fn tell(v: Item) { match v { Item.Nil => { println("nil"); } Item.Text(t) => { println(t); } Item.Ref(n) => { show(n); } Item.Num(i) => { println(i); } } }
impl Box {
    fn first(self) -> str { if self.texts.len > 0 { return self.texts.get(0); } return self.words[0]; }
    fn swap_out(self, own n: *Node) -> *Node { let old = move self.node; self.node = n; return old; }
    fn rename(self, s: str) -> int { if self.node != null { self.node.name = s; } self.words[1] = s; return s.len; }
}
fn kind(s: str) -> int { match s { "even" => { return 1; } "lit" => { return 2; } _ => { return 3; } } }
fn deep(own n: *Node, i: int) -> *Node { if i <= 0 { return n; } let m = mk(i); m.next = move n; return deep(move m, i - 1); }
fn cut(n: *Node) -> *Node { let at = n; while at != null && at.next != null { if at.next.next == null { return move at.next; } at = at.next; } return null; }
fn vowel(b: *Box, n: *Node, i: int) -> bool { return (n != null && n.val > i || b.rename(f"v{i}") > 1) && b.first() == label(i); }
fn apply(f: fn(str, str) -> str, a: str) -> str { return f(a, "-"); }
fn twice(a: str, b: str) -> str { return a + b + a; }
fn total(own v: *Vec<*Node>) -> int ensures result * result >= v.len * 0 { let t = 0; for n in v { t += n.val; } return t; }
fn swap(w: str[], i: int, j: int) { let t = w[i]; w[i] = w[j]; w[j] = t; }
fn both(a: *Node, b: *Node) { if a == null || b == null { return; } let p = a.name; b.name = "both"; println(p, b.name); }
fn trade(a: *Node, b: *Node) { if a == null || b == null { return; } let t = a.tag; a.tag = b.tag; b.tag = t; a.peer = b.peer; }
fn late(n: *Node) -> str { if n == null { return "none"; } defer n.next = null; return n.name; }
fn cur(i: int) -> *Cur { let c = new Cur { all: new_vec<*Node>(), first: mk(i), at: null, word: "w", view: view("v", null), up: null, pane: new Pane { at: null, word: "p", hint: "h" } }; c.all.push(mk(i + 1)); return c; }
impl Cur {
    fn seek(self, i: int) { if i >= 0 && i < self.all.len { self.at = self.all.get(i); self.word = self.at.name; } }
    fn mark(self) { if self.first != null { self.at = self.first; self.view.s = self.first.name; } }
    fn aim(self, s: str, n: *Node) { self.view = view(s, n); }
    fn say(self, s: str) { self.word = s; }
    fn look(self, s: str) { self.view.s = s; }
    fn face(self, n: *Node) { self.view.n = n; }
    fn wipe(self) { self.all.clear(); }
    fn reset(self) { self.at = null; self.word = ""; self.view = view("", null); }
    fn over(self) { self.reset(); self.wipe(); self.first = null; }
    fn tell(self) { println(self.word, self.view.s); show(self.at); show(self.view.n); }
    fn pin(self, s: str, n: *Node) { self.pane.word = s; self.pane.at = n; }
    fn unpin(self) { self.pane.word = "none"; self.pane.at = null; }
    fn read(self) { println(self.pane.word, self.pane.hint); show(self.pane.at); }
    fn extend(self, i: int) { self.all.push(mk(i)); let e = self.all.get(self.all.len - 1); if self.at != null { self.at.peer = e; self.at.tag = e.name; } self.at = e; }
    fn chain(self) { if self.at != null { self.at.peer = self.first; } self.at = self.first; }
    fn alone(self) -> int { if self.up != null { self.up.clear(); } return 1; }
}
fn hang(v: *Vec<*Cur>, i: int) { let c = cur(i); c.up = v; v.push(c); }
fn marked(i: int) -> *Cur { let c = cur(i); c.seek(0); c.view.s = c.first.name; c.first.tag = c.first.name; c.first.peer = c.at; return c; }
fn refit(c: *Cur, i: int) { c.first = mk(i); c.at = c.first; c.view.s = c.first.name; }
fn barter(a: *Cur, b: *Cur) { let t = move a.pane; a.pane = move b.pane; b.pane = t; }
fn strip(c: *Cur) -> *Node { return move c.first; }
fn gut(own c: *Cur) -> *Node { return move c.first; }
fn pull(v: *Vec<*Cur>) -> *Node { if v.len == 0 { return null; } let c = v.pop(); return move c.first; }
fn patch(v: *Vec<*Cur>, i: int) { if v.len == 0 { return; } let c = v.pop(); if i % 2 == 0 { c.first = mk(i); } v.push(c); }
fn graft(v: *Vec<*Cur>) { if v.len < 2 { return; } let a = v.pop(); let b = v.pop(); a.first = move b.first; v.push(a); }
fn point(v: *Vec<*Node>) { for n in v { n.peer = v.get(v.len - 1); n.tag = n.peer.name; } }
fn calm(v: *Vec<*Node>) { for n in v { n.peer = null; n.tag = ""; } }
fn shift(v: *Vec<*Node>, w: *Vec<*Node>) { while v.len > 0 { w.push(v.pop()); } }
fn halve(v: *Vec<*Cur>, w: *Vec<*Node>) { if v.len > 0 { let c = v.pop(); w.push(move c.first); } }
fn give(a: *Node, b: *Node) { if a != null && b != null { b.next = move a.next; } }
fn pack(v: *Vec<*Node>, i: int) -> *Node { let n = mk(i); if v.len > 0 { n.next = v.pop(); } return n; }
struct Row { own name: str; n: int; own cells: str[]; }
enum Note { Nil, Text(str), List(str[]), Line(Row) }
struct Pair<A> { own a: *A; n: int; }
struct Page { own notes: Note[]; own last: Option<Row>; }
fn row(i: int) -> Row { return Row { name: f"r{i}", n: i, cells: [label(i), "c"] }; }
fn pair(i: int) -> *Pair<Row> { return new Pair<Row> { a: new Row { name: f"a{i}", n: i, cells: [label(i)] }, n: i }; }
fn unpair(own p: *Pair<Row>) -> *Row { if p == null { return null; } return move p.a; }
fn repair(p: *Pair<Row>, i: int) { if p == null { return; } p.a = unpair(pair(i)); }
fn held(p: *Pair<Row>) -> str { if p == null || p.a == null { return "none"; } return p.a.name; }
fn note(i: int) -> Note { if i == 0 { return Note.Nil; } if i == 1 { return Note.List([label(i), "l"]); } if i == 2 { return Note.Line(row(i)); } return Note.Text(f"t{i}"); }
fn notes(i: int) -> Note[] { let out = make Note[2]; if i > 2 { return out; } out[i % 2] = note(i); return out; }
fn may(i: int) -> Option<Note[]> { if i % 3 == 0 { return Option.None; } let got = [note(i), note(i + 1)]; if i == 4 { return Option.None; } return Option.Some(got); }
fn some(i: int) -> Option<int> { let kept = may(i)?; let more = [note(3)]; let row = may(i + 1)?; return Option.Some(kept.len + row.len); }
fn page(i: int) -> Page { return Page { notes: notes(i), last: Option.Some(row(i)) }; }
fn turn(v: Note[], own n: Note) -> Note { let old = move v[0]; v[0] = n; return old; }
fn renote(v: Note[], i: int) { for at in 0..v.len { if at == i { continue; } v[at] = note(i); if i > 3 { return; } } }
fn trim(v: Option<str>[], s: Option<str>) { v[1] = v[0]; v[0] = s; }
fn sift(v: *Vec<*Cur>, i: int) { let w = new_vec<*Cur>(); while v.len > 0 { let c = v.pop(); if c.all.len != i { w.push(c); } } while w.len > 0 { v.push(w.pop()); } }
'''

DEFAULT = {'str': '"end"', '*Node': 'null', 'int': '0'}
# A `peer` is a node that somebody else owns. An owned pointer mixed with one
# from a plain field is never freed, so generated code keeps them apart. For
# the same reason only functions, which borrow their arguments, set plain fields.
VALUES = {
    'str': '"none"', '*Node': 'null', 'int': '0', '*Vec<str>': 'new_vec<str>()',
    '*Vec<*Node>': 'new_vec<*Node>()', '*Box': 'box(1)', 'str[]': '["p", "q"]',
    'Option<str>': 'word(1)', 'Option<*Node>': 'maybe(1)', 'Result<int, str>': 'check(1)',
    '*Map<int, str>': 'new_map<int, str>()', '*Map<str, *Node>': 'new_map<str, *Node>()',
    'Item': 'Item.Nil', 'Option<Item>': 'wrap(0, null)', 'Result<Item, *Node>': 'read(1)',
    '*Cur': 'cur(1)', '*Vec<*Cur>': 'new_vec<*Cur>()', 'peer': 'null', 'View': 'view("v", null)', 'Row': 'row(1)', '*Pair<Row>': 'pair(1)', 'Note': 'Note.Nil', 'Note[]': 'notes(1)', 'Option<str>[]': '[word(1), word(2)]', 'Row[]': '[row(1), row(2)]', 'Page': 'page(1)', '*Vec<Note>': 'new_vec<Note>()', '*Vec<*Vec<str>>': 'new_vec<*Vec<str>>()', 'fn(str, str) -> str': 'pick',
}

# `move` cannot leave these types without a value.
EMPTY = {'View': 'View { s: "", n: null }', 'Result<int, str>': 'Result.Ok(0)', 'Result<Item, *Node>': 'Result.Err(null)'}


class Block:
    """A statement with a body, or one line if `parts` is empty."""
    def __init__(self, text, parts=(), fixed=False):
        self.text, self.parts, self.fixed = text, list(parts), fixed

    def lines(self, out, depth=1):
        out.append(('    ' * depth + self.text, self))
        for body, closing in self.parts:
            for item in body:
                item.lines(out, depth + 1)
            out.append(('    ' * depth + closing, self))

    def remove(self, gone):
        for body, _ in self.parts:
            body[:] = [item for item in body if item is not gone]
            for item in body:
                item.remove(gone)


class Program:
    def __init__(self, rng, shared):
        self.rng, self.count, self.functions, self.known = rng, 0, [], []
        # Half of the programs keep values in variables of the module.
        kinds = [ty for ty in VALUES if ty not in ('int', 'peer') and not ty.startswith('fn')]
        self.shared = [(self.name('g'), rng.choice(kinds)) for _ in range(rng.randint(1, 6))] if shared else []
        for _ in range(rng.randrange(4)):
            self.functions.append(self.function())
        self.functions.append(self.function(main=True))

    def name(self, prefix):
        self.count += 1
        return f'{prefix}{self.count}'

    def function(self, main=False):
        rng = self.rng
        params, scope = [], list(self.shared)
        for _ in range(0 if main else rng.randint(1, 3)):
            ty = rng.choice(('str', '*Node', '*Node', '*Vec<str>', '*Vec<*Node>', '*Box', 'str[]', 'int'))
            own = ty != 'int' and rng.random() < 0.3
            name = self.name('p')
            params.append((own, name, ty))
            scope.append((name, ty))
        result = 'int' if main else rng.choice(('str', '*Node', 'int'))
        self.result = result
        body = self.body(scope, rng.randint(4, 14 if main else 7), 0, False)
        if not main and rng.random() < 0.8:
            body.append(Block(f'return {self.value(result, scope, 2)};'))
        body.append(Block(f'return {DEFAULT[result]};', fixed=True))
        name = 'start' if main else self.name('f')
        text = ', '.join(f'{"own " * own}{n}: {t}' for own, n, t in params)
        self.known.append((name, [t for _, _, t in params], result)) if not main else None
        return Block(f'fn {name}({text}) -> {result} {{', [(body, '}')], fixed=True)

    def body(self, scope, size, depth, loop):
        scope = list(scope)
        return [self.statement(scope, depth, loop) for _ in range(size)]

    def of(self, scope, ty):
        names = [n for n, t in scope if t == ty]
        return self.rng.choice(names) if names else None

    def number(self, scope):
        return self.of(scope, 'int') if self.rng.random() < 0.4 and self.of(scope, 'int') else str(self.rng.randrange(6))

    def condition(self, scope):
        n, s, node = self.number(scope), self.of(scope, 'str'), self.of(scope, '*Node')
        options = [f'{n} > {self.rng.randrange(5)}', f'label({n}).len > 4', f'({n} + 1) % 2 == 0']
        options += [f'{s} != null && {s}.len > 3'] if s else []
        options += [f'{node} != null', f'{node} != null && {node}.name == "n2"'] if node else []
        box, text = self.of(scope, '*Box'), self.of(scope, '*Vec<str>')
        options += [f'f"{{{n}}}" + "x" == label({n})', f'({n} > 2 && f"a{{{n}}}".len > 1 || kind(label({n})) == 1)', f'kind({s or f"label({n})"}) < 3']
        options += [f'vowel({box}, {node or "null"}, {n})', f'{box}.first() == {s or "label(1)"}', f'({n} > 2 || {box}.rename(label({n})) > 3)'] if box else []
        options += [f'({text}.len > 0 && {text}.pop() == "even")', f'({text}.len > 0 && {text}.get(0) == label({n}))'] if text else []
        return self.rng.choice(options)

    def value(self, ty, scope, depth):
        """An expression of a type. Variables are often given away with `move`."""
        rng, i = self.rng, self.number(scope)
        var = self.of(scope, ty)
        if var and rng.random() < 0.45:
            return rng.choice((var, var, f'move {var}'))
        sub = (lambda t: self.value(t, scope, depth - 1)) if depth else (lambda t: VALUES[t])
        node, box, nodes, texts, words = (self.of(scope, t) for t in ('*Node', '*Box', '*Vec<*Node>', '*Vec<str>', 'str[]'))
        cur, pair = self.of(scope, '*Cur'), self.of(scope, '*Pair<Row>')
        options = {
            'int': [i, f'eat({sub("*Node")})', f'({sub("str")}).len', f'total({sub("*Vec<*Node>")})'],
            'str': ['"lit"', f'f"s{i}"', f'f"{{{var or f"label({i})"}}}-{i}"', f'label({i})', f'pick({sub("str")}, {sub("str")})', f'{sub("str")} + "x"', f'apply({sub("fn(str, str) -> str")}, {sub("str")})'],
            '*Node': [f'mk({i})', f'mk({i})', f'bigger({sub("*Node")}, {sub("*Node")})', f'last({sub("*Node")})',
                      f'new Node {{ val: {i}, name: {sub("str")}, next: {sub("*Node")}, tag: "u", peer: null }}'],
        }.get(ty, [VALUES[ty]])
        if ty == 'str':
            options += [f'{node}.name', f'{node}.tag'] if node else []
            options += [f'{texts}.get(0)', f'{texts}.pop()'] if texts else []
            options += [f'{words}[{rng.randrange(2)}]'] if words else []
            options += [f'held({pair})'] if pair else []
            options += [f'{box}.first()', f'{box}.words[1]', f'{box}.texts.pop()'] if box else []
            options += [f'{cur}.word', f'{cur}.view.s'] if cur else []
            options += [f'late({sub("*Node")})']
        if ty == '*Node':
            options += [f'{node}.next', f'move {node}.next'] if node else []
            options += [f'{nodes}.get(0)', f'{nodes}.pop()'] if nodes else []
            options += [f'{box}.node', f'move {box}.node', f'{box}.swap_out({sub("*Node")})'] if box else []
            options += [f'pack({nodes}, {i})'] * 2 if nodes else []
            options += [f'deep({sub("*Node")}, {self.rng.randrange(4)})'] + ([f'cut({node})'] if node else [])
            curs = self.of(scope, '*Vec<*Cur>')
            options += [f'strip({cur})', f'gut({cur})', f'move {cur}.first'] if cur else []
            options += [f'pull({curs})'] * 2 if curs else []
        if ty == 'Option<str>':
            options += [f'Option.Some({sub("str")})', f'word({i})']
        if ty == 'Option<*Node>':
            options += [f'Option.Some({sub("*Node")})', f'maybe({i})'] + ([f'find({nodes}, {i})'] * 2 if nodes else [])
        if ty == 'Result<int, str>':
            options += [f'Result.Err({sub("str")})', f'check({i})', f'Result.Ok({i})']
        if ty == 'Item':
            options += [f'item({i})', f'Item.Text({sub("str")})', f'Item.Ref({sub("*Node")})', f'lend({i}, {sub("*Node")})']
        if ty == 'Option<Item>':
            options += [f'Option.Some({sub("Item")})', f'wrap({i}, {sub("*Node")})']
        if ty == 'Result<Item, *Node>':
            options += [f'Result.Ok({sub("Item")})', f'Result.Err({sub("*Node")})', f'read({i})']
        note = self.of(scope, 'Note[]')
        page, rows = self.of(scope, 'Page'), self.of(scope, 'Row[]')
        if ty == 'Note':
            options += [f'note({i})', f'Note.Text({sub("str")})', f'Note.List({sub("str[]")})', f'Note.Line({sub("Row")})']
            options += [f'{note}[0]', f'move {note}[1]', f'turn({note}, {sub("Note")})', f'{note}[1].clone()'] * 2 if note else []
        if ty == 'Note[]':
            options += [f'[{sub("Note")}, {sub("Note")}]', f'notes({i})', 'make Note[2]'] + ([f'{note}[..]', f'{note}.clone()'] if note else [])
            options += [f'{page}.notes', f'move {page}.notes'] if page else []
        if ty == 'Row':
            options += [f'row({i})', f'Row {{ name: {sub("str")}, n: {i}, cells: {sub("str[]")} }}']
            options += [f'{rows}[1]', f'move {rows}[0]', f'{rows}[0].clone()'] if rows else []
        if ty == '*Pair<Row>':
            options += [f'pair({i})', f'new Pair<Row> {{ a: unpair({sub("*Pair<Row>")}), n: {i} }}', 'null']
            options += [f'{var}.clone()'] if var else []
        if ty == 'Row[]':
            options += [f'[{sub("Row")}, {sub("Row")}]'] + ([f'{rows}[0..2]'] if rows else [])
        if ty == 'Option<str>[]':
            options += [f'[{sub("Option<str>")}, {sub("Option<str>")}]', 'make Option<str>[2]']
        if ty == 'Page':
            options += [f'page({i})', f'Page {{ notes: {sub("Note[]")}, last: Option.Some({sub("Row")}) }}']
        if ty == 'str[]':
            options += [f'[{sub("str")}, {sub("str")}]', 'make str[2]'] + ([f'{box}.words', f'move {box}.words'] if box else [])
        if ty == '*Vec<str>':
            rows = self.of(scope, '*Vec<*Vec<str>>')
            options += [f'{box}.texts', f'move {box}.texts'] if box else []
            options += [f'{rows}.get(0)', f'{rows}.pop()'] if rows else []
        if ty == 'View':
            options += [f'view({sub("str")}, {sub("*Node")})'] * 3
        if ty == 'peer' and node:
            options += [f'{node}.peer', f'{node}.next', f'peer({node})', f'last({node})', f'bigger({node}, {self.of(scope, "*Node")})']
            options += [f'{nodes}.get(0)'] if nodes else []
        if ty.startswith('fn'):
            options.append('twice')
        if ty == 'peer' and cur:
            options += [f'{cur}.at', f'{cur}.view.n', f'{cur}.first']
        if ty == 'View' and cur:
            options += [f'{cur}.view'] * 2
        if ty == '*Box':
            options.append(f'box({i})')
        if ty == '*Cur':
            rows = self.of(scope, '*Vec<*Cur>')
            options += [f'cur({i})', f'marked({i})'] + ([f'{rows}.pop()', f'{rows}.get(0)'] if rows else [])
        calls = [c for c in self.known if c[2] == ty]
        if calls and depth and rng.random() < 0.5:
            name, params, _ = rng.choice(calls)
            return f'{name}({", ".join(sub(p) for p in params)})'
        return rng.choice(options)

    def statement(self, scope, depth, loop):
        rng = self.rng
        roll = rng.random()
        if roll < 0.24 or not scope:
            ty = rng.choice([t for t in VALUES if t != 'int'] + ['str', '*Node', '*Node'])
            name = self.name('v')
            text = f'let {name}: {ty.replace("peer", "*Node")} = {self.value(ty, scope, 2)};'
            scope.append((name, ty))
            return Block(text)
        if roll < 0.40 and depth < 3:
            return self.compound(scope, depth, loop)
        if roll < 0.44:
            exits = ['break;', 'continue;'] if loop else []
            exits += [f'return {self.value(self.result, scope, 1)};']
            return Block(f'if {self.condition(scope)} {{ {rng.choice(exits)} }}')
        name, ty = rng.choice(scope)
        return Block(self.simple(name, ty, scope))

    def simple(self, name, ty, scope):
        rng, i = self.rng, self.number(scope)
        text, node = (lambda: self.value('str', scope, 1)), (lambda: self.value('*Node', scope, 1))
        lent = self.of(scope, '*Node')
        row, curs = self.of(scope, '*Vec<*Node>'), self.of(scope, '*Vec<*Cur>')
        options = {
            'int': [f'println({name});'],
            'str': [f'println({name});', f'println({name} == "even", {name});', f'{name} = {text()};', f'{name} = {name} + "y";'],
            '*Node': [f'show({name});', f'show({name});', f'{name} = {node()};', f'if {name} != null {{ {name}.name = {text()}; }}',
                      f'if {name} != null {{ {name}.next = {node()}; }}', f'relabel({name}, {text()});', f'free({name});',
                      f'if {name} != null {{ {name}.tag = "z"; {name}.val += 1; }}', f'{name} = move {name}.next;', f'eat(move {name});',
                      f'defer show({name});', f'if {name} != null {{ let t = move {name}.name; {name}.name = t + "m"; }}',
                      f'if {name} != null {{ let t = move {name}.next; show(t); {name}.next = {node()}; }}', f'if {name} != null {{ free({name}.next); }}']
                     + ([f'linked({name}, {lent});', f'adopt({name}, {lent});', f'both({name}, {lent});', f'trade({name}, {lent});', f'give({name}, {lent});'] if lent else []),
            '*Vec<str>': [f'{name}.push({text()});', f'{name}.push({text()});', f'if {name}.len > 0 {{ {name}.set(0, {text()}); }}',
                          f'if {name}.len > 0 {{ println({name}.get(0)); }}', f'if {name}.len > 0 {{ {name}.pop(); }}', f'{name}.clear();',
                          f'{name} = {self.value(ty, scope, 1)};'],
            '*Vec<*Node>': [f'{name}.push({node()});', f'{name}.push({node()});', f'if {name}.len > 0 {{ {name}.set(0, {node()}); }}',
                            f'if {name}.len > 0 {{ show({name}.get(0)); }}', f'if {name}.len > 0 {{ {name}.pop(); }}', f'{name}.clear();',
                            f'if {name}.len > 0 {{ eat({name}.pop()); }}', f'for n in {name} {{ show(n); }}',
                            f'point({name});', f'calm({name});', f'for n in {name} {{ n.peer = {name}.get(0); tagged(n, {text()}); }}',
                            f'for n in {name} {{ n.peer = null; if n.val > {i} {{ n.tag = ""; }} }}', f'for n in {name} {{ n.tag = ""; n.peer = null; }}']
                           + ([f'shift({row}, {name});'] * 3 if row != name else []) + ([f'halve({curs}, {name});'] * 2 if curs else []),
            '*Box': [f'push({name}, {i});', f'println(pop({name}));', f'show({name}.node);', f'{name}.node = {node()};',
                     f'{name}.texts.push({text()});', f'{name}.words[0] = {text()};', f'{name}.words = [{text()}, "r"];', f'{name} = box({i});',
                     f'{name}.texts = new_vec<str>();', f'println({name}.words[1], {name}.texts.len);',
                     f'println({name}.first());', f'show({name}.swap_out({node()}));', f'{name}.rename({text()});', f'show(cut({name}.node));'],
            'peer': [f'show({name});', f'{name} = {self.value(ty, scope, 1)};', f'if {name} != null {{ {name}.name = {text()}; }}']
                    + ([f'linked({lent}, {name});'] * 2 if lent else []),
            'Item': [f'tell({name});', f'tell({name});', f'{name} = {self.value(ty, scope, 1)};', f'tell(move {name});'],
            'View': [f'use({name});', f'println({name}.s);', f'{name} = {self.value(ty, scope, 1)};', f'show({name}.n);'],
            '*Cur': [f'{name}.tell();', f'{name}.tell();', f'{name}.seek({i});', f'{name}.mark();', f'{name}.aim({text()}, {lent or "null"});',
                     f'{name}.wipe();', f'{name}.reset();', f'{name}.over();', f'{name}.first = {node()};', f'{name}.at = {name}.first;',
                     f'{name}.extend({i});', f'{name}.extend({i});', f'{name}.chain();', f'if {name}.at != null {{ {name}.at.peer = {name}.first; tagged({name}.at, {text()}); }}',
                     f'{name}.say({text()});', f'{name}.look({text()});', f'{name}.face({lent or "null"});', f'{name}.word = "lit";', f'{name} = {self.value(ty, scope, 1)};',
                     f'if {name}.first != null {{ {name}.first.name = {text()}; }}', f'{name}.all.push({node()});', f'{name}.alone();',
                     f'refit({name}, {i});', f'show(strip({name}));', f'{name}.pin({text()}, {lent or "null"});', f'{name}.unpin();',
                     f'{name}.read();', f'println({name}.pane.word);', f'println({name}.pane.hint);', f'{name}.pane.hint = "lit";', f'{name}.pane.word = "";',
                     f'{name}.pane.at = {name}.first; {name}.pane.word = {name}.word; {name}.read();', f'barter({name}, {self.of(scope, "*Cur")});'],
            '*Vec<*Cur>': [f'hang({name}, {i});', f'hang({name}, {i});', f'{name}.clear();', f'for c in {name} {{ c.tell(); }}',
                           f'if {name}.len > 0 {{ let c = {name}.get(0); c.alone(); }}', f'if {name}.len > 0 {{ {name}.get(0).mark(); }}',
                           f'if {name}.len > 0 {{ let c = {name}.pop(); c.seek(0); c.tell(); }}', f'{name}.push(marked({i}));', f'{name}.push(marked({i}));',
                           f'patch({name}, {i});', f'graft({name});', f'sift({name}, {i});', f'show(pull({name}));',
                           f'for c in {name} {{ refit(c, {i}); c.tell(); }}', f'for c in {name} {{ c.at = c.first; c.tell(); }}',
                           f'for c in {name} {{ c.pane.at = c.first; c.pane.word = c.word; c.read(); }}', f'for c in {name} {{ c.unpin(); }}', f'for c in {name} {{ c.at = null; c.say({text()}); }}',
                           f'for c in {name} {{ c.reset(); }}', f'for c in {name} {{ c.extend({i}); c.chain(); }}', f'for c in {name} {{ c.at = {name}.get(0).first; }}',
                           f'for c in {name} {{ println(c.pane.word, c.pane.hint); c.pin({text()}, c.first); c.read(); c.pane.word = ""; }}',
                           f'if {name}.len > 0 {{ let c = {name}.pop(); c.tell(); show(c.first); }}'],
            '*Vec<*Vec<str>>': [f'{name}.push({self.value("*Vec<str>", scope, 1)});', f'if {name}.len > 0 {{ {name}.get(0).push({text()}); }}',
                                f'{name}.clear();', f'for row in {name} {{ for cell in row {{ print(cell, ""); }} }}'],
            '*Map<str, *Node>': [f'{name}.insert({text()}, {node()});', f'{name}.remove({text()});', f'{name}.clear();',
                                 f'match {name}.get({text()}) {{ Option.Some(m) => {{ show(m); }} Option.None => {{ println("no"); }} }}'],
            'Note': [f'println({name});', f'println({name});', f'{name} = {self.value(ty, scope, 1)};', f'let {self.name("t")} = move {name};'],
            'Row': [f'println({name});', f'{name}.name = {text()};', f'{name}.cells[1] = {text()};', f'{name} = {self.value(ty, scope, 1)};', f'{name}.cells = [{text()}, "z"];'],
            '*Pair<Row>': [f'println(held({name}));', f'repair({name}, {i});', f'{name} = {self.value(ty, scope, 1)};', f'if {name} != null {{ {name}.a = null; }}',
                           f'if {name} != null && {name}.a != null {{ {name}.a.name = {text()}; {name}.a.cells[0] = {text()}; }}', f'label(eat(mk({name}.n)));'],
            'Row[]': [f'println({name});', f'{name}[1] = {self.value("Row", scope, 1)};', f'{name}[0].name = {text()};', f'{name}[0] = move {name}[1];'],
            'Note[]': [f'println({name});', f'println({name}[1]);', f'{name}[0] = {self.value("Note", scope, 1)};', f'{name}[1] = {self.value("Note", scope, 1)};', f'renote({name}, {i});', f'{name}[0] = move {name}[1];',
                       f'{name} = {self.value(ty, scope, 1)};', f'println(some({i}));'],
            'Option<str>[]': [f'println({name});', f'{name}[0] = {name}[1];', f'{name}[1] = {self.value("Option<str>", scope, 1)};', f'trim({name}, {self.value("Option<str>", scope, 1)});', f'{name}[0] = move {name}[1];'],
            'Page': [f'println({name});', f'{name}.notes = {self.value("Note[]", scope, 1)};', f'{name}.notes[1] = {self.value("Note", scope, 1)};', f'{name}.last = Option.None;', f'{name}.last = Option.Some({self.value("Row", scope, 1)});'],
            '*Vec<Note>': [f'println({name});', f'{name}.push({self.value("Note", scope, 1)});', f'{name}.push(note({i}));', f'{name}.clear();'] + ([f'{name}.push(move {self.of(scope, "Note[]")}[0]);'] if self.of(scope, 'Note[]') else []),
            'str[]': [f'swap({name}, 0, 1);', f'{name}[1] = {text()};', f'println({name}.len, {name}[0] == null);', f'{name}[0] = {name}[1];'],
            '*Map<int, str>': [f'{name}.insert({i}, {text()});', f'{name}.remove({i});', f'println({name}.contains({i}));', f'{name}.clear();',
                               f'match {name}.get({i}) {{ Option.Some(m) => {{ println(m); }} Option.None => {{ println("no"); }} }}'],
        }.get(ty, [f'{name} = {self.value(ty, scope, 1)};'])
        if rng.random() < 0.12:
            # No calls with `requires` here: this test is not about the prover.
            plain = [o for o in options if not re.search(r'defer|get|set|pop|swap|first|total|\[', o)]
            return f'defer {rng.choice(plain)}' if plain else options[0]
        if rng.random() < 0.12 and ty != 'int':
            return f'if {self.condition(scope)} {{ {name} = {self.value(ty, scope, 1)}; }}'
        return rng.choice(options)

    def compound(self, scope, depth, loop):
        rng = self.rng
        inner = lambda extra=(), loops=loop: self.body(scope + list(extra), rng.randint(1, 4), depth + 1, loops)
        x = self.name('x')
        choices = [ty for _, ty in scope if ty.startswith(('Option', 'Result', '*Vec<str', '*Vec<*Node', 'str[]', 'Note[]'))]
        kind = rng.choice(['if', 'else', 'for', 'while', 'arena', 'block'] + choices)
        if kind == 'if':
            return Block(f'if {self.condition(scope)} {{', [(inner(), '}')])
        if kind == 'else':
            return Block(f'if {self.condition(scope)} {{', [(inner(), '} else {'), (inner(), '}')])
        if kind == 'for':
            return Block(f'for {x} in 0..{rng.randint(0, 4)} {{', [(inner([(x, 'int')], True), '}')])
        if kind == 'while':
            step = Block(f'{x} += 1;', fixed=True)
            loop_block = Block(f'while {x} < {rng.randint(0, 4)} && {self.condition(scope)} {{', [([step] + inner([(x, 'int')], True), '}')])
            return Block('{', [([Block(f'let {x} = 0;', fixed=True), loop_block], '}')])
        if kind in ('arena', 'block'):
            return Block('arena {' if kind == 'arena' else '{', [(inner(loops=False if kind == 'arena' else loop), '}')])
        name = self.of(scope, kind)
        if kind == 'Option<str>[]':
            kind = 'Option<str>'
            name = f'{name}[0]'
        if kind.startswith('*Vec') or kind.endswith('[]'):
            item = '*Node' if 'Node' in kind else 'Note' if 'Note' in kind else 'str'
            return Block(f'for {x} in {name} {{', [(inner([(x, item)], True), '}')])
        first, second = ('Result.Ok', 'Result.Err') if kind.startswith('Result') else ('Option.Some', 'Option.None')
        payload = {'Option<str>': 'str', 'Option<*Node>': '*Node', 'Option<Item>': 'Item', 'Result<Item, *Node>': 'Item'}.get(kind, 'int')
        other = [(x, '*Node' if 'Node' in kind else 'str')] if kind.startswith('Result') else []
        source = rng.choice([name, name, f'move {name}', self.value(kind, scope, 1)])
        arms = [(inner([(x, payload)]), f'}} {second}{f"({x})" if other else ""} => {{'), (inner(other), '} }')]
        return Block(f'match {source} {{ {first}({x}) => {{', arms)

    def render(self):
        lines = []
        for function in self.functions:
            function.lines(lines, 0)
        shared = [f'let {name}: {ty} = {VALUES[ty]};' for name, ty in self.shared]
        # What a variable holds at the end is not a leak, so take it out. That
        # leaves an empty slice in two blocks behind, see `Program.kept`.
        taken = ' '.join(f'{name} = {EMPTY[ty]};' if ty in EMPTY else f'{{ let last = move {name}; }}' for name, ty in self.shared)
        main = f'fn main() {{ let code = start(); {taken} println("{END}", code); }}'
        return PRELUDE + '\n'.join([*(text for text, _ in lines), *shared, main, '']), [item for _, item in lines]

    def kept(self):
        """How many blocks the variables of the module hold at the end."""
        return sum(2 for _, ty in self.shared if ty.endswith('[]') or ty in ('Row', 'Page'))

    def remove(self, gone):
        for function in self.functions:
            function.remove(gone)


def run(argv, **extra):
    return subprocess.run(argv, capture_output=True, timeout=60, env={**os.environ, **extra})


def build_guard(folder):
    """Compiles the library that watches every allocation of a program."""
    guard = folder / ('guard.dylib' if MAC else 'guard.so')
    shared = ['clang', '-dynamiclib'] if MAC else ['cc', '-shared', '-fPIC']
    subprocess.run([*shared, '-O1', '-w', '-o', guard, ROOT / 'tests/ownership_guard.c'], check=True)
    return guard


def accepted(qedc, program, entry, binary, flags, codes):
    """Removes rejected statements until the program compiles."""
    rng = random.Random(1)
    for _ in range(400):
        source, items = program.render()
        entry.write_text(source)
        built = run([qedc, 'build', entry, *flags, '-o', binary])
        if built.returncode == 0:
            return source
        text = (built.stdout + built.stderr).decode()
        code, line = re.search(r'error\[(E\d+)\]', text), re.search(r'\.qed:(\d+):', text)
        if 'panicked at' in text or not code or not line:
            raise AssertionError(f'compiler failure\n{text}\n{source}')
        codes[code.group(1)] += 1
        first = PRELUDE.count('\n') + 1
        guilty = [int(line.group(1))] + [int(n) for n in re.findall(r'line (\d+)', text)]
        guilty = [items[n - first] for n in guilty if 0 <= n - first < len(items) and not items[n - first].fixed]
        if not guilty:
            return None
        program.remove(guilty[0] if rng.random() < 0.8 else guilty[-1])
    return None


def check(qedc, guard, folder, seed, codes):
    program = Program(random.Random(seed), seed % 2 == 0)
    entry, binary = folder / f'p{seed}.qed', folder / f'p{seed}'
    source = accepted(qedc, program, entry, binary, MODES[seed // 2 % len(MODES)], codes)
    if source is None:
        return 'dropped'
    try:
        keep = run([binary], **{PRELOAD: str(guard)}, GUARD_KEEP='1')
        wipe = run([binary], **{PRELOAD: str(guard)})
    except subprocess.TimeoutExpired:
        raise AssertionError(f'seed {seed}: does not stop\n{source}')
    counts = re.search(rb'guard leaked=(-?\d+) double=(\d+) foreign=(\d+)', wipe.stderr)
    fault = re.search(rb'guard fault=(\d+)', wipe.stderr)
    ended = END.encode() in wipe.stdout
    said = [re.findall(rb'^(?:RUNTIME|ASSERTION|PANIC).*', run.stderr, re.M) for run in (keep, wipe)]
    same = (keep.stdout, keep.returncode, said[0]) == (wipe.stdout, wipe.returncode, said[1])
    bad_frees = counts and counts.group(2, 3) != (b'0', b'0')
    leaked = counts and ended and int(counts.group(1)) != program.kept()
    # Without counts and without a fault nobody knows how the program ended.
    crashed = int(fault.group(1)) >= 4096 if fault else not counts
    silent = not fault and not ended and b'CONTRACT VIOLATION' not in wipe.stderr
    # The pool finds an object that is freed twice before the guard sees it.
    twice = b'freed twice' in wipe.stdout + wipe.stderr + keep.stdout + keep.stderr
    if not same or bad_frees or twice or leaked or crashed or silent:
        raise AssertionError(f'seed {seed}: same output {same}, {wipe.stderr[-200:]!r}, status {wipe.returncode}\n{source}')
    entry.unlink()
    binary.unlink()
    return 'null pointer' if fault else 'clean' if ended else 'stopped by a check'


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--qedc', type=Path, default=ROOT / 'target/release/qedc')
    parser.add_argument('--seed', type=int, default=1)
    parser.add_argument('--cases', type=int, default=200)
    parser.add_argument('--jobs', type=int, default=4)
    args = parser.parse_args()
    codes, results = collections.Counter(), collections.Counter()
    with tempfile.TemporaryDirectory(dir=ROOT / 'target') as temp:
        folder = Path(temp)
        guard = build_guard(folder)

        def one(seed):
            try:
                return check(args.qedc.resolve(), guard, folder, seed, codes)
            except (AssertionError, subprocess.TimeoutExpired) as error:
                print(f'{error}\n', flush=True)
                return 'FAILED'
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as workers:
            for done, result in enumerate(workers.map(one, range(args.seed, args.seed + args.cases)), 1):
                results[result] += 1
                if done % 100 == 0:
                    print(done, dict(results), flush=True)
    print('Programs:', dict(results))
    print('Rejected statements:', dict(codes.most_common()))
    raise SystemExit(results['FAILED'] > 0)


if __name__ == '__main__':
    main()
