from itertools import product
from random import Random
from unittest import TestCase, skipUnless

from research.general.complexity import uniform as u
from research.general.complexity.reach import Routing
from research.general.orbits.orbits import EXE


def bfs(g, s, z, r):
    seen = {s}
    for _ in range(1 << r):
        seen |= {b for a, b in g if a in seen}
    return z in seen


class ReachTest(TestCase):
    def test_small_graphs(self):
        for n in (1, 2):
            vertices = range(n)
            pairs = list(product(vertices, repeat=2))
            k = n.bit_length()-1
            for mask in range(1 << len(pairs)):
                g = {e for i, e in enumerate(pairs) if mask >> i & 1}
                for a, b in pairs:
                    for t in range(k+1):
                        self.assertEqual(Routing(k, t, a, b).evaluate(g), bfs(g, a, b, t))

    def test_cutoff(self):
        chain = {(0, 1), (1, 2), (2, 3), (2, 1)}
        for t in range(3):
            self.assertEqual(Routing(2, t, 0, 3).evaluate(chain), t == 2)
        self.assertFalse(Routing(2, 2, 0, 3).evaluate(chain-{(1, 2)}))

    def test_random_walks(self):
        rng = Random(122040)
        for _ in range(20):
            g = {e for e in product(range(4), repeat=2) if rng.randrange(4) == 0}
            a, b = rng.randrange(4), rng.randrange(4)
            self.assertEqual(Routing(2, 2, a, b).evaluate(g), bfs(g, a, b, 2))

    def test_address(self):
        r = Routing(2, 1, 0, 3)
        n = u.amount(r.depth)
        self.assertEqual(r.ticks, 12+122040*64)
        pins = list(r.pins())
        self.assertEqual(len(pins), n)
        for i, p in enumerate(pins):
            self.assertEqual(r.command(i), p)
            self.assertEqual(r.wire(u.finger.WIDTH*(n-i)-1-u.finger.PIN), p)
        self.assertEqual({p for p in pins if isinstance(p, tuple)},
                         {(0, 1), (0, 2), (0, 3), (1, 3), (2, 3)})
        g = {(0, 1), (1, 3)}
        row = u.centered(r.commands(g))
        rng = Random(9586)
        for j in [0, 1, 2*r.ticks, *[rng.randrange(2*r.ticks+1) for _ in range(2500)]]:
            p = r.wire(j)
            self.assertEqual(int(row.data[j]), int(p in g) if isinstance(p, tuple) else p)

    def test_large_index(self):
        r = Routing(30, 30, 0, 2**30-1)
        # Follow the first half of the path through midpoint 0 in every round.
        self.assertEqual(r.walk(0)[0], 1)
        self.assertEqual(r.ticks, 12+122040*2**1860)
        self.assertEqual(r.wire(2*r.ticks), 0)
        self.assertIn(r.wire(0), (0, 1))

    def test_reject(self):
        with self.assertRaises(ValueError):
            Routing(1, 2, 0, 2)
        r = Routing(1, 1, 0, 1)
        with self.assertRaises(IndexError):
            r.command(u.amount(2))
        with self.assertRaises(IndexError):
            r.wire(-1)
        with self.assertRaises(IndexError):
            r.wire(2*r.ticks+1)

    @skipUnless(EXE.is_file(), "build orbit_fast for raw simulation")
    def test_raw(self):
        # No squaring. A direct edge is enough and all loops are implicit.
        r = Routing(2, 0, 0, 3)
        for g in ({(0, 1), (1, 3)}, {(0, 3)}):
            self.assertEqual(r.physical(g)[1], int((0, 3) in g))
