"""Deciding designated-one reachability for all three-entry cyclic tables.

The height bounds count complete tape passes starting at zero. This operates
on the source program alone. It does not inspect a Rule 30 observation.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from itertools import product

from research.general.rule30.rule30 import Program, binary


def encode(start, word):
    return (start+len(word)) % 3, tuple((start+i) % 3 for i, b in enumerate(binary(word)) if b == "1")


@dataclass(frozen=True)
class Table:
    moves: tuple[int, ...]
    rules: tuple[tuple[int, ...], ...]

    @classmethod
    def compile(cls, program, mark):
        if len(program.rules) != 3 or mark not in range(3):
            raise ValueError("supply exactly three rules and a mark in 0, 1, 2")
        data = [encode(0, program.rules[(a+mark-2) % 3]) for a in range(3)]
        return cls(*zip(*data))

    def child(self, p, a):
        return tuple((p+i) % 3 for i in self.rules[a])

    def step(self, p, word):
        output = []
        for a in word:
            output.extend(self.child(p, a))
            p = (p+self.moves[a]) % 3
        return p, tuple(output)

    def bound(self, size):
        """Use the smaller case-specific cutoffs when available."""
        for a, b in ((0, 1), (1, 0)):
            if self.rules[a]:
                continue
            if len(set(self.rules[b])) >= 2:
                return "one repeated word", 3
            if self.moves[b] == 0:
                return "run deletion", size+1
            if len(self.rules[b]) >= 3:
                return "long block", 2
            return "bounded pairs", fuel(size)
        if not any(self.moves[:2]):
            return "fixed phase", 2
        if 0 in self.moves[:2]:
            return "one moving color", 6
        if any(len(set(rule)) >= 2 for rule in self.rules[:2]):
            return "forced stream", 12
        if any(len(rule) >= 2 for rule in self.rules[:2]):
            return "five-token obstruction", 6
        return "constant length", fuel(size)


def fuel(n):
    return 3*3**(4*n+1)+32


class Tree:
    """Represent long silent generations with shared binary subtrees.

    The node numbers 0, 1, 2 denote single colors. Number 3 is empty.
    """
    EMPTY = 3

    def __init__(self, table):
        self.table = table
        self.nodes = [None]*4
        self.marks = [False, False, True, False]
        self.intern = {}
        self.cache = {}

    def join(self, a, b):
        if a == self.EMPTY:
            return b
        if b == self.EMPTY:
            return a
        key = (a, b)
        if key not in self.intern:
            self.intern[key] = len(self.nodes)
            self.nodes.append(key)
            self.marks.append(self.marks[a] or self.marks[b])
        return self.intern[key]

    def build(self, w):
        layer = list(w)
        while len(layer) > 1:
            if len(layer) % 2:
                layer.append(self.EMPTY)
            layer = [self.join(layer[i], layer[i+1]) for i in range(0, len(layer), 2)]
        return layer[0] if layer else self.EMPTY

    def step(self, p, node):
        """Memoized generation evaluation using only the two component results."""
        stack = [(p, node)]
        while stack:
            q, key = work = stack[-1]
            if work in self.cache:
                stack.pop()
                continue
            if key == self.EMPTY:
                value = work
            elif key < self.EMPTY:
                value = (q+self.table.moves[key]) % 3, self.build(self.table.child(q, key))
            else:
                a, b = self.nodes[key]
                if (q, a) not in self.cache:
                    stack.append((q, a))
                    continue
                m, u = self.cache[q, a]
                if (m, b) not in self.cache:
                    stack.append((m, b))
                    continue
                r, v = self.cache[m, b]
                value = r, self.join(u, v)
            self.cache[work] = value
            stack.pop()
        return self.cache[p, node]


@dataclass(frozen=True)
class Decision:
    case: str
    limit: int
    first: int | None

    @property
    def marked(self):
        return self.first is not None


def classify(table, state):
    case, bound = table.bound(len(state[1]))
    seen = set()
    if case in ("bounded pairs", "constant length"):
        # Literal words in finite space permit exact cycle detection.
        for n in range(bound+1):
            if 2 in state[1]:
                return Decision(case, bound, n)
            if state in seen:
                break
            seen.add(state)
            state = table.step(*state)
    else:
        tree = Tree(table)
        state = state[0], tree.build(state[1])
        for n in range(bound+1):
            if tree.marks[state[1]]:
                return Decision(case, bound, n)
            if state in seen:
                break
            seen.add(state)
            state = tree.step(*state)
    return Decision(case, bound, None)


def decide(program, mark, word, phase=0):
    if phase not in range(3):
        raise ValueError("invalid starting phase")
    table = Table.compile(program, mark)
    return classify(table, encode((phase+2-mark) % 3, word))


def five():
    """Enumerate the 972 starting phase pairs of the monochrome growth test."""
    def longest(table, p, q, remaining):
        if not remaining:
            return 0
        best = 0
        for a in (0, 1):
            u = table.child(p, a)
            if 2 in u:
                continue
            nxt, v = table.step(q, u)
            if 2 not in v:
                best = max(best, 1+longest(table, (p+table.moves[a]) % 3, nxt, remaining-1))
        return best

    terms = [0]*6
    for d, e, m, n in product((1, 2), repeat=4):
        if m == n == 1:
            continue
        for r, s in product(range(3), repeat=2):
            table = Table((d, e), ((r,)*m, (s,)*n))
            for p, q in product(range(3), repeat=2):
                terms[longest(table, p, q, 5)] += 1
    return tuple(terms)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="10,01,")
    parser.add_argument("--mark", type=int, default=2)
    parser.add_argument("--phase", type=int, default=0)
    parser.add_argument("--five", action="store_true")
    parser.add_argument("words", nargs="*")
    args = parser.parse_args()
    if args.five:
        print("maximum supported path length, capped at five", dict(enumerate(five())))
    program = Program(tuple(args.rules.split(",")))
    for word in args.words:
        print(repr(word), decide(program, args.mark, word, args.phase))
