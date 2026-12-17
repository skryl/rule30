import unittest
from random import Random
from bisect import bisect_right
from itertools import product

from research.double.live_grid.double_live_grid import Instruction, State
from research.two.column_regions.two_column_regions import canonical, cascade, check, limit, ranks, region, simple
from research.two.column_sheet.two_column_sheet import TRANSFER, date, replay
from research.two_reach.pool.two_reach_pool import catalog


class Regions(unittest.TestCase):
    def test_representatives(self):
        self.assertEqual(region(6, 2).stages, 247254)
        for p in product(catalog(2), repeat=2):
            self.assertTrue(check(p, ranks(p)))
        p = cascade(2)
        rank = ranks(p)
        self.assertEqual(rank, (3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 0))
        self.assertFalse(check(p, rank[::-1]))
        self.assertFalse(check(p, (0,)*len(p)))
        self.assertTrue(check(p, rank))
        self.assertEqual(limit(p, 0, 2), 435852210322588266480)

    def test_hard_component(self):
        op = Instruction("incX", 1)
        p = (Instruction("incX", 6),)+TRANSFER[1:]+(op,)
        self.assertIsNone(limit(p, 0, 2))
        self.assertFalse(simple(p, range(len(p))))
        self.assertIsNotNone(limit(TRANSFER+(op,), 0, 2))
        # A closed six-instruction group never exits.
        p = p[:4]+(Instruction("decX", 3, 0),)+p[5:]
        self.assertTrue(check(p, ranks(p)))

    def test_no_route(self):
        # The six-instruction component exits into a closed loop, so
        # taking each SCC separately would reject this machine.
        p = (Instruction("incX", 6),)+TRANSFER[1:5]+(
            Instruction("incY", 5), Instruction("incX", 1), Instruction("halt"))
        self.assertFalse(check(p, (1, 1, 1, 1, 1, 0, 1, 0)))
        self.assertEqual(ranks(p), (0,)*8)
        self.assertEqual(canonical(p), (0,)*8)
        self.assertTrue(check(p, ranks(p)))
        self.assertIsNotNone(limit(p, 0, 2))
        self.assertEqual(replay(p, State(0, 1, 1)), ((), ()))

    def test_partition(self):
        rng = Random(30)
        for n in range(1, 14):
            ops = catalog(n)
            for _ in range(64):
                p = tuple(rng.choices(ops, k=n-1))+(Instruction("halt"),)
                r, s = ranks(p), canonical(p)
                self.assertEqual(check(p, r), check(p, s))
                self.assertLess(max(s), n)
                for i, j in product(range(n), repeat=2):
                    self.assertEqual(r[i] == r[j], s[i] == s[j])

    def test_layers(self):
        for layers in range(3):
            p = cascade(layers)
            for x, y in product(range(2), repeat=2):
                a, b, t = x, y, 0
                for i in range(layers):
                    t += 3*(b if i%2 else a)+1
                    if i%2:
                        a, b = a+2*b, 0
                    else:
                        a, b = 0, b+2*a
                t += date(a, b)
                source = s = State(0, x, y)
                for _ in range(t):
                    self.assertNotEqual(p[s.pc].kind, "halt")
                    s = s.step(p)
                self.assertEqual(p[s.pc].kind, "halt")
                hits, ends = replay(p, source, 2)
                self.assertEqual(len(hits), 1)
                self.assertEqual(bisect_right(ends, hits[0]), t)
        self.assertEqual(hits, (1626,))
        self.assertEqual(ends[-1], 1651)

    def test_invalid(self):
        for r in [(), (1,), (0, -1), (0, 1.0)]:
            self.assertFalse(check((Instruction("halt"),)*2, r))
        with self.assertRaises(ValueError):
            cascade(-1)
        with self.assertRaises(ValueError):
            limit(TRANSFER, 7, 2)
