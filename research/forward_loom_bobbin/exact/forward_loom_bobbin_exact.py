"""Exact Bobbin selectors, circuit exhaustion and program dispatch.

Raw dispatch examples run every individual command. Large compiled
circuits use shared concatenations for the exact FIFO of one residues.
"""
from argparse import ArgumentParser
from collections import deque
from functools import cache
from typing import NamedTuple

from research.forward_loom_bobbin.overview.forward_loom_bobbin import B, P, TABLE, W, X, Y
from research.forward_loom_bobbin.circuit.forward_loom_bobbin_circuit import INPUTS, NAND, XOR, section
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import load, steer

WEST = (
    '11100040100003311400433300111000',
    '1110001111403300001433311100033400433300111000',
    '00110033111100031111233334004000311133111401000033400433300111000',
    '00110313333001110003311400433300111000',
    '0011003311110003111122233334004233300111000',
)
EAST = (
    '001100331111000311112223333400400133311100111000',
    '00110001133100033222200003111000033111400433300111000',
    '00110033111100031111222213311110121111000033000433300111000',
    '00110033111100313312111100001000033111400433300111000',
    '11331333110000100003311400433300111000',
)
FIVE = '00000'
MORE = '001100331111433300111000'


def mux(x, y):
    return ''.join(WEST[int(r)] for r in x)+''.join(EAST[int(r)] for r in y)


def key(p, q, word):
    return steer((q-p+1) % 5, tuple((int(r)-p+1) % 5 for r in word)).translate(
        str.maketrans('01', '32'))


def image(bits):
    return bits.translate(str.maketrans('01', '21'))+'3'


def dispatch(x, y, bit):
    """Equal-width ordinary input selecting between two arbitrary X/Y runs."""
    if bit not in (0, 1) or set(x+y) - {'0', '1'}:
        raise ValueError("supply binary words and a binary control")
    body = FIVE+mux(key(1, 0, image(x)), key(3, 0, image(y)))
    front = key(0, 1, body)
    return ''.join((P, X, Y, B, W)[int(r)] for r in front)+(B if bit else '00000')*2


def raw_dispatch(x, y, bit):
    """Check every command through seven generations and the exact new tape."""
    queue = deque(dispatch(x, y, bit))
    t = 0
    for _ in range(7):
        for _ in range(len(queue)):
            if queue.popleft() == '1':
                queue.extend(TABLE[t % 5])
            t += 1
    tape = ''.join(queue)
    if t % 5 or tape != load((x, y)[bit]):
        raise AssertionError("program handoff")
    return t, tape


class Report(NamedTuple):
    command: int
    phase: int
    appendant: str


class Result(NamedTuple):
    length: int
    reports: tuple[Report, ...]
    terminal: int
    empty: int | None


def cap(n):
    if n == 0:
        return 520
    return 650*(cap(n-1)+96)+520


class Pool:
    """Each integer ID names a residue string or a concatenation of two IDs."""

    def __init__(self):
        self.nodes, self.length, self.threes, self.first = [], [], [], []
        self.leaf = cache(self._leaf)
        self.pair = cache(self._pair)
        self.copies = cache(self._copies)
        self.lift = cache(self._lift)
        self.node = cache(self._node)
        self.control = cache(self._control)
        self.sweep = cache(self._sweep)
        self.leaf('')  # ID zero is empty.

    def _leaf(self, digits):
        i = len(self.nodes)
        self.nodes.append(digits)
        self.length.append(len(digits))
        self.threes.append(digits.count('3'))
        self.first.append(int(digits[0]) if digits else None)
        return i

    def _pair(self, a, b):
        if not a or not b:
            return a or b
        i = len(self.nodes)
        self.nodes.append((a, b))
        self.length.append(self.length[a]+self.length[b])
        self.threes.append(self.threes[a]+self.threes[b])
        self.first.append(self.first[a])
        return i

    def join(self, *parts):
        if not parts:
            return 0
        if len(parts) == 1:
            return parts[0]
        n = len(parts)//2
        return self.pair(self.join(*parts[:n]), self.join(*parts[n:]))

    def _copies(self, node, n):
        if not n:
            return 0
        if n == 1:
            return node
        half = self.copies(node, n//2)
        return self.join(half, half, node if n % 2 else 0)

    def digit(self, node, index):
        if not 0 <= index < self.length[node]:
            raise IndexError(index)
        while isinstance(self.nodes[node], tuple):
            left, right = self.nodes[node]
            if index < self.length[left]:
                node = left
            else:
                index -= self.length[left]
                node = right
        return int(self.nodes[node][index])

    def symbol(self, node, index):
        """Look up a literal raw tape cell without expanding the whole tape."""
        if index == 30*self.length[node]:
            return '0'
        pos, dx = divmod(index, 30)
        r = self.digit(node, pos)
        return (Y if dx//5 == (r+3) % 5 else X)[dx % 5]

    def _lift(self, side, node, p):
        """Encode a destination word under a selected branch, before final padding."""
        table = (WEST, EAST)[side]
        data = self.nodes[node]
        if isinstance(data, tuple):
            a, left = self.lift(side, data[0], p)
            b, right = self.lift(side, data[1], a)
            return b, self.pair(left, right)
        parts = []
        for c in data:
            q = (int(c)+4) % 5
            parts.extend([self.leaf(table[3])]*((q-p) % 5))
            parts.append(self.leaf(table[2]))
            p = q
        return p, self.join(*parts)

    def branch(self, p, q, x, y):
        a, u = self.lift(0, x[1], p)
        b, v = self.lift(1, y[1], q)
        return self.join(u, self.copies(self.leaf(WEST[3]), (x[0]-a) % 5),
                         v, self.copies(self.leaf(EAST[3]), (y[0]-b) % 5))

    def quiet(self, n):
        if n < 0:
            raise ValueError("slot overflow")
        r = (4+4*(n % 5)) % 5
        return self.pair(self.copies(self.leaf(MORE), r),
                         self.copies(self.leaf(FIVE), (n+96-24*r)//5))

    def _node(self, n, truth):
        def arm(v):
            if not n:
                return 1+2*truth[v], 0
            half = len(truth)//2
            return 0, self.node(n-1, truth[v*half:(v+1)*half])

        body = self.branch(0, 0, arm(0), arm(1))
        return self.pair(self.quiet(cap(n)-self.length[body]), body)

    def _control(self, n):
        if not n:
            end = self.branch(1, 3, (4, self.leaf('0')), (0, 0))
            return self.pair(self.leaf(FIVE), end)
        dest = 0, self.control(n-1)
        return self.pair(self.leaf(FIVE), self.branch(1, 3, dest, dest))

    def compile(self, bits, gates=XOR):
        """Each input has one slot. Gate definitions do not use the input values."""
        fields = []
        for i, x in enumerate(bits):
            if x not in (0, 1):
                raise ValueError("invalid bit")
            fields.append(self.node(i, (x,)*(2 << i)))
        for i, (l, r) in enumerate(gates, start=len(bits)):
            if not 0 <= l < i or not 0 <= r < i:
                raise ValueError("earlier wires required")
            # All local histories include one leading initialization bit.
            truth = tuple(1-((j >> (i-l-1)) & 1)*((j >> (i-r-1)) & 1)
                          for j in range(2 << i))
            fields.append(self.node(i, truth))
        return self.join(self.control(len(fields)), *reversed(fields))

    def _sweep(self, p, node):
        data = self.nodes[node]
        if isinstance(data, tuple):
            left, right = data
            return self.pair(self.sweep(p, left),
                             self.sweep((p+self.threes[left]) % 5, right))
        return self.leaf(section(data, p))

    def execute(self, node, n):
        """Run actual FIFO generations after the two exact X/Y loading sweeps."""
        size = self.length[node]
        t, width, p = 60*size+1, 10*size, 1
        reports = []
        for i in range(5*(n+1)):
            if (t+width) % 5 != p or not node:
                raise AssertionError("invalid queue boundary")
            if i and i % 5 == 0:
                if self.first[node] != 0 or p not in (1, 3):
                    raise AssertionError("missing generated high")
                reports.append(Report(t+width, p, TABLE[p]))
            t += width
            width = 5*self.length[node]-4*self.threes[node]
            node, p = self.sweep(p, node), (p+self.threes[node]) % 5
        if p == 0 and not node:
            empty = t+width
        elif p == 4 and self.length[node] == 1 and self.first[node] == 0:
            empty = None
        else:
            raise AssertionError("unexpected terminal state")
        return Result(30*size+1, tuple(reports), t, empty)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--nand', action='store_true')
    args = parser.parse_args()
    gates = NAND if args.nand else XOR
    pool = Pool()
    for bits in INPUTS:
        node = pool.compile(bits, gates)
        out = pool.execute(node, len(bits)+len(gates))
        print('input', bits, 'length', out.length)
        print('  high commands', [(r.command, r.appendant) for r in out.reports])
        print('  first empty', out.empty if out.empty is not None else 'never')
    for b in range(2):
        t, word = raw_dispatch('10', '1001', b)
        print('raw dispatch', b, 'phase-zero queue at command', t, word)


if __name__ == '__main__':
    main()
