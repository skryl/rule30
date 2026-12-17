from itertools import product
from unittest import TestCase

from research.double.live_grid.double_live_grid import Instruction as I, State
from research.two_reach.overview import two_reach as r


class ReachTest(TestCase):
    def test_fixed_syntax_every_instruction(self):
        # The same two formulas are evaluated on all 13^2 two-label tables.
        ops = ([I("halt")] + [I(k, q) for k in ("incX", "incY") for q in range(2)] +
               [I(k, q, t) for k in ("decX", "decY") for q, t in product(range(2), repeat=2)])
        for pc in range(2):
            raw = r.formula(2, pc, 1)
            f = r.trim(raw)
            for p in product(ops, repeat=2):
                for x, y in product((0, 4), repeat=2):
                    s = State(pc, x, y)
                    stopped = p[s.step(p).pc].kind == "halt"
                    self.assertEqual(r.evaluate(p, x, y, raw), stopped)
                    self.assertEqual(r.evaluate(p, x, y, f), stopped)

    def test_splits_and_unbounded_inputs(self):
        p = (I("decX", 0, 1), I("halt"))
        for h in range(3):
            raw = r.formula(2, 0, h)
            f = r.trim(raw)
            d, k = r.bounds(2, h)
            self.assertLessEqual(r.depth(f), r.depth(raw))
            self.assertLessEqual(r.rank(f), r.rank(raw))
            self.assertLessEqual(r.depth(raw), d)
            self.assertLessEqual(r.rank(raw), k)
            for x in (0, 1, 2, 2**100):
                self.assertEqual(r.evaluate(p, x, 10**90, f), x < h)
                self.assertEqual(r.evaluate(p, x, 10**90, raw), x < h)

    def test_empty_and_padding(self):
        self.assertEqual(r.trim(r.some_true(())), r.ZERO)
        self.assertEqual(r.trim(r.formula(7, 4, 0)), ("atom", ("terminal", 4)))
        with self.assertRaises(ValueError):
            r.formula(3, 3, 0)
