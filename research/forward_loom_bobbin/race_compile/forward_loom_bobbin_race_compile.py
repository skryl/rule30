"""Replay Bobbin programs on integer comparisons using shared binary substrings.

A node is a literal digit or a concatenation of earlier nodes. A source pass
is memoized by (node, starting command modulo five). All widths, command
counts, residues and final words are exact. No comparison value enters the
construction of an input row.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.cyclic.scan_bobbin_circuit.cyclic_scan_bobbin_circuit import ADAPTER, BOTH, compile_list, neither, rounds
from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, load
from research.forward_loom_bobbin.race.forward_loom_bobbin_race import EARLIER, MARK


@dataclass(frozen=True)
class Le:
    left: str
    right: str


class Words:
    """Intern concatenations, leaving repeated substrings shared."""

    empty = 5

    def __init__(self):
        self.parts = [()] * 6
        self.width = [1] * 5 + [0]
        self.index = {}
        self.cache = {}
        self.prefixes = [tuple(range(5))]
        self.table = tuple(self.literal(w) for w in TABLE)
        self.marks = tuple(self.literal(load(MARK[str(r)], 0)) for r in range(5))

    def join(self, pieces):
        row = tuple(i for i in pieces if i != self.empty)
        if not row:
            return self.empty
        if len(row) == 1:
            return row[0]
        if len(row) > 64:
            return self.join(self.join(row[i:i+32]) for i in range(0, len(row), 32))
        if row not in self.index:
            self.index[row] = len(self.parts)
            self.parts.append(row)
            self.width.append(sum(self.width[i] for i in row))
        return self.index[row]

    def literal(self, digits):
        return self.join(map(int, digits))

    def text(self, word, limit=10000):
        if self.width[word] > limit:
            raise ValueError('refusing to expand a long word')
        return str(word) if word < 5 else ''.join(self.text(x, limit) for x in self.parts[word])

    def transform(self, word, table, phase=0):
        """Replace each leaf using its absolute position, preserving order."""
        key = word, table, phase
        if key in self.cache:
            return self.cache[key]
        if word < 5:
            result = table[word][phase]
        else:
            pieces = []
            for child in self.parts[word]:
                pieces.append(self.transform(child, table, phase))
                phase = (phase+self.width[child]) % 5
            result = self.join(pieces)
        self.cache[key] = result
        return result

    def sweep(self, word, time):
        return self.transform(word, ((self.empty,)*5, self.table), time % 5)

    def state(self, word, time):
        u = self.transform(word, ((self.empty,)*5, tuple(range(5))), time % 5)
        return State((time+self.width[word]) % 5, tuple(map(int, self.text(u))))

    def pack(self, word):
        x = self.transform(word, tuple((m,)*5 for m in self.marks))
        return self.join([x, self.literal(load('0000'))])

    def lift(self, n, digits):
        """Fixed inverse substitution. Only five new nodes per level."""
        if n < 0:
            raise ValueError('negative depth')
        while len(self.prefixes) <= n:
            prev = self.prefixes[-1]
            self.prefixes.append(tuple(
                self.join(prev[int(c)] for c in str(r).translate(EARLIER))
                for r in range(5)))
        return self.join(self.prefixes[n][int(c)] for c in digits)

    def cap(self, n, q, word):
        return self.join((self.lift(n, '3'*q), word, self.lift(n, '3'*(5-q))))

    def race(self, i, j):
        center = self.cap(2*i, 3, self.literal('11111'))
        return self.cap(2*j+3, 3, self.cap(2*j+1, 2, center))

    def plan(self, pattern, n, data):
        return self.join(data[c] if c in data else self.lift(n, c) for c in pattern)

    def adapt(self, k, w):
        first = self.cap(k, 4, w)
        mid = self.cap(k+1, 0, first)
        data = {'A': self.cap(k+2, 0, self.cap(k+1, 1, first)),
                'B': self.cap(k+2, 1, mid), 'C': self.cap(k+2, 3, mid)}
        return self.plan(ADAPTER, k+3, data)

    def direct(self, k, r, u):
        return self.cap(k+2, (r+2) % 5, self.plan(BOTH, k, {'A': u, 'B': u}))

    def pin(self, n, sigma, r, wire):
        if isinstance(wire, bool):
            return self.lift(2*n+15, str(r) if wire else '')
        i, j = sigma[wire.left], sigma[wire.right]
        if not (0 <= i <= n and 0 <= j <= n):
            raise ValueError('operand outside supplied bound')
        return self.direct(2*n+12, r, self.adapt(2*n+4, self.race(i, j)))

    def setup(self, n, sigma, formulas):
        if n < 0:
            raise ValueError('negative bound')
        board = compile_list(formulas)
        wires = {p: self.pin(n, sigma, *p) for p in set(board)}
        return self.pack(self.join(wires[p] for p in board))

    def advance(self, w, n, time=0):
        for _ in range(n):
            w, time = self.sweep(w, time), time+self.width[w]
        return w, time


def example():
    """Emit 00001 for x≤y and 01000 otherwise."""
    p = Le('x', 'y')
    return [False, neither(p, p), False, False, p]


def execute(n, sigma, formulas):
    graph = Words()
    u = graph.setup(n, sigma, formulas)
    stage = 2*n+17+rounds(formulas)
    launched, t = graph.advance(u, stage)
    next_word, t1 = graph.advance(launched, 1, t)
    return graph.width[u], t, graph.state(launched, t), t1, graph.text(next_word)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('x', type=int)
    parser.add_argument('y', type=int)
    parser.add_argument('--bound', type=int, required=True)
    args = parser.parse_args()
    sigma = {'x': args.x, 'y': args.y}
    width, t, fifo, t1, after = execute(args.bound, sigma, example())
    print(f'input bits={width}')
    print(f'launch command={t} {fifo}')
    print(f'next command={t1} tape={after}')
    expected = '00110' if args.x <= args.y else '00100'
    if after != expected or t1 % 5 != 0:
        raise AssertionError('different Bobbin continuation')


if __name__ == '__main__':
    main()
