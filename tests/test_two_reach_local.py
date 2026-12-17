from itertools import product
from unittest import TestCase

from research.double.live_grid.double_live_grid import Instruction as I, State
from research.two_reach.overview import two_reach as r
from research.two_reach.overview import two_reach_local as local


class LocalReachTest(TestCase):
    def test_manhattan_intersections(self):
        a = (2, 3, -5)
        self.assertEqual(len(list(local.midpoints(3, a, 2, 1, None))), 39)
        self.assertEqual(list(local.midpoints(3, a, 2, 1, (1, 6, -5))),
                         [(q, 5, -5) for q in range(3)])
        self.assertFalse(list(local.midpoints(3, a, 2, 1, (1, 6, -6))))

    def test_halting_and_rank(self):
        programs = ((I("decX", 1, 2), I("decY", 0, 2), I("halt")),
                    (I("incY", 1), I("decX", 0, 2), I("halt")),
                    (I("incX", 2), I("decY", 2, 1), I("halt")))
        for h in range(6):
            f = local.formula(3, 0, h)
            d, k = local.bounds(3, h)
            self.assertLessEqual(r.depth(f), d)
            self.assertLessEqual(r.rank(f), k)
            for p in programs:
                for x, y in product((0, 1, 2**90), repeat=2):
                    s = State(0, x, y)
                    for _ in range(h):
                        s = s.step(p)
                    self.assertEqual(r.evaluate(p, x, y, f), p[s.pc].kind == "halt")

    def test_equivalence_and_reduction(self):
        for h in range(3):
            f = local.formula(2, 1, h)
            g = r.formula(2, 1, h)
            self.assertLess(r.rank(f), r.rank(g))
            for op in (I("incY"), I("decX", 1, 0), I("decY", 0, 1), I("halt")):
                for x, y in product(range(2), repeat=2):
                    p = (I("halt"), op)
                    self.assertEqual(r.evaluate(p, x, y, f), r.evaluate(p, x, y, g))

    def test_invalid_inputs(self):
        with self.assertRaises(ValueError):
            local.formula(0, 0, 2)
        with self.assertRaises(ValueError):
            local.bounds(2, -1)
