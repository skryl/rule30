"""Two independent registers on the original five Bobbin rules.

The control is unrolled to a finite budget. Concatenation sharing keeps
the exact FIFO representation small. All tests are ordinary whole
sweeps with no runtime inspection of either register.
"""
from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.forward_loom_bobbin.exact.forward_loom_bobbin_exact import Pool
from research.forward_loom_bobbin.scale.forward_loom_bobbin_scale import ROUTES
from research.forward_loom_bobbin.overview.forward_loom_bobbin import X
from research.forward_loom_bobbin.spool.forward_loom_bobbin_spool import card
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import load

WEST = "30004334333010000334004114333000111"
EAST = "110003122223111000031111211110123333400100031"
ARRIVE = "1100031224343111331211000110033"
LEAVE = "310331002111101011000111"
LEAD = ROUTES["pop"][0][:9]
UP = ROUTES["push"][0][:-1]+"14"
DOWN = ROUTES["pop"][0][14:-1]+"14"
FLUSH = "34"+ROUTES["clear"][0]
# Halt iff both X and Y are positive, with two steps allowed.
EXAMPLE = (("decX", 1, 3), ("decY", 2, 3), ("halt",), ("incY", 3))


class Result(NamedTuple):
    cells: int
    sweeps: int
    date: int
    length: int
    empty: int | None


class Machine(Pool):
    def __init__(self):
        super().__init__()
        self.extend = cache(self._extend)

    def _extend(self, p, node):
        """Use the phase-only 3s and the one-child 2 of Fifo.steer."""
        block = self.nodes[node]
        if isinstance(block, tuple):
            q, a = self.extend(p, block[0])
            r, b = self.extend(q, block[1])
            return r, self.pair(a, b)
        parts = []
        for x in block:
            q = (int(x)-1) % 5
            parts.append(self.leaf("3"*((q-p) % 5)+"2"))
            p = q
        return p, self.join(*parts)

    def key(self, p, q, node):
        t, u = self.extend(p, node)
        return self.pair(u, self.leaf("3"*((q-t) % 5)))

    def route(self, entry, end, node):
        for p, q in zip(reversed(entry), reversed(end), strict=True):
            node = self.key(int(p), int(q), node)
        return node

    def hold(self, p, phases, control):
        quiet = "4"*len(phases)
        incoming = str(p)+phases[:-1]
        return (self.route(incoming, quiet, control[0]),
                self.route(quiet, phases, control[1]))

    def inc(self, control):
        return self.hold(4, "34", self.hold(4, UP, control))

    def dec(self, yes, no):
        c = self.hold(0, DOWN, yes)
        resume = no[0], self.pair(no[1], self.leaf("11"))
        d = self.hold(3, "2", self.hold(4, "4"*21, resume))
        left = self.join(self.leaf(WEST), self.branch(1, 3, (1, c[0]), (3, d[0])),
                         self.leaf(ARRIVE))
        right = self.join(self.leaf(LEAVE), self.branch(1, 3, (1, c[1]), (3, d[1])),
                          self.leaf(EAST))
        return self.hold(4, "34", self.hold(4, LEAD, (left, right)))

    def rotate(self, control):
        return self.key(4, 4, control[1]), control[0]

    def discard(self, halt):
        tail = self.key(4, 4, self.leaf("" if halt else "0"))
        return self.route("4"+FLUSH[:-1], FLUSH, 0), self.route(FLUSH, FLUSH, tail)

    def build(self, program, budget, pc=0):
        if budget < 0:
            raise ValueError("negative budget")

        @cache
        def at(n, q):
            opcode, *args = program[q]
            if n == 0 or opcode == "halt":
                return self.discard(opcode == "halt")
            ends = [at(n-1, r) for r in args]
            if opcode in ("incX", "decX"):
                ends = [self.rotate(c) for c in ends]
            if opcode in ("incX", "incY"):
                out = self.inc(*ends)
            elif opcode in ("decX", "decY"):
                out = self.dec(*ends)
            else:
                raise ValueError(opcode)
            return self.rotate(out) if opcode.endswith("X") else out

        return at(budget, pc)

    def board(self, control, x, y):
        if x < 0 or y < 0:
            raise ValueError("negative register")
        one = self.leaf("1")
        return self.join(control[0], self.copies(one, 2*5**x),
                         control[1], self.copies(one, 2*5**y))

    def raw(self, node, i):
        size = 30*self.length[node]
        if not 0 <= i < size+16:
            raise IndexError(i)
        if i >= size:
            return (X*3+"0")[i-size]
        k, j = divmod(i, 30)
        return load(card(self.digit(node, k)))[j]

    def replay(self, node):
        """Start after two installation sweeps and only inspect silence or survival."""
        n = self.length[node]
        date, width, p, steps = 60*n+31, 10*n+3, 4, 0
        while node and (p != 4 or self.threes[node]):
            if (date+width) % 5 != p:
                raise AssertionError("wrong write phase")
            date += width
            width = 5*self.length[node]-4*self.threes[node]
            node, p = self.sweep(p, node), (p+self.threes[node]) % 5
            steps += 1
        return Result(30*n+16, 2+steps, date, width, None if node else date+width)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--budget", type=int, default=2)
    args = parser.parse_args()
    m = Machine()
    c = m.build(EXAMPLE, args.budget)
    print(m.replay(m.board(c, args.x, args.y)))
