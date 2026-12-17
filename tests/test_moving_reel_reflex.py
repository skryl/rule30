import unittest
from itertools import product

from research.moving_reel.reflex.moving_reel_reflex import EXAMPLE, State, expand, orbit, replay


class ReflexTest(unittest.TestCase):
    def test_eight_cases(self):
        slots = list(product((0, 1), repeat=3))
        self.assertEqual(orbit(slots, full=True, edit=True)[1:], ("00001100", "00001000", ()))

    def test_x_fork(self):
        self.assertEqual(expand(EXAMPLE, 2), [5, 7, 6, 8])
        for x, exits, label in ((0, (7, 8), 8), (1, (5, 6), 6), (2, (5, 6), 5)):
            r = replay(EXAMPLE, State(0, x, 0), edit=x == 1)
            self.assertEqual(r.intermediate[-2:], exits)
            self.assertEqual(r.result, (0, 1, label))
            self.assertEqual(r.alarms, (28072,) if x == 1 else ())

    def test_loop_and_zero(self):
        p = (("decX", 0, 1), ("decX", 0, 2), ("halt",))
        self.assertTrue(replay(p, State(0, 0, 1)).alarms)
        self.assertEqual(replay(p, State(0, 3, 0)).result, (0, 0, 1, 2))

    def test_other_program(self):
        with self.assertRaises(ValueError):
            replay((("decX", 0, 1), ("halt",)), State(0, 1, 0))
