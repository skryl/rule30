from itertools import product
from unittest import TestCase

from research.double.live_grid.double_live_grid import Instruction as I, State
from research.two.barrington import two_barrington as barrington
from research.two_feedback.five import two_feedback_five as five
from research.two_reach.overview import two_reach_local as local
from research.two_reach.overview import two_reach_unique as u


class UniqueReachTest(TestCase):
    def test_count_reduction(self):
        for h, expected in enumerate((11, 571, 11341, 222841, 597581)):
            f = u.plan(2, 0, h)
            self.assertEqual(u.count(f), expected)
            self.assertLessEqual(expected, u.bound(2, h))
            self.assertLessEqual(expected, barrington.count(local.formula(2, 0, h)))

    def test_both_registers(self):
        p = (I("decX", 1, 0), I("decY", 0, 2), I("halt"))
        n = u.count(u.plan(3, 0, 2))
        for x, y, wanted in product((0, 2**80), (0, 1), (False, True)):
            w = tuple(u.commands(p, State(0, x, y), 2, wanted))
            self.assertEqual(len(w), n)
            self.assertEqual(five.evaluate(w) == 0, bool(x and not y) == wanted)

    def test_valid_on_every_packet(self):
        p = (I("decY", 0, 1), I("halt"))
        f = u.plan(2, 0, 1)
        for q, y in product(range(6), range(2)):
            w = tuple(int(u.read(p, 7, y, c[1])) if isinstance(c, tuple) else c
                      for c in u.script(f, q))
            for s in range(5):
                self.assertEqual(five.execute(w, s), s if y else barrington.CYCLES[q][s])

    def test_uninterrupted_physical_gate(self):
        p = (I("decX", 0, 1), I("halt"))
        for x, edit in ((0, None), (1, None), (0, 0)):
            w = tuple(u.commands(p, State(0, x, 99), 1))
            self.assertEqual(len(w), 571)
            r = five.replay(w, edit=edit)
            self.assertEqual(r.commands, w)
            self.assertEqual(r.date, 51315)
            self.assertEqual(r.hits, (r.date,) if not x and edit is None else ())

    def test_invalid(self):
        with self.assertRaises(ValueError):
            u.plan(1, 1, 0)
        with self.assertRaises(ValueError):
            u.bound(1, -1)
        with self.assertRaises(ValueError):
            tuple(u.commands((I("halt"),), State(0, 1, 1), 0, 3))
