import unittest
from itertools import product

from research.coupler.stripe_select.coupler_stripe_select_bank_latch import cell, replay
from research.general.orbits.orbits import EXE


class SelectBankLatchTests(unittest.TestCase):
    def test_local_vote(self):
        for a, u, c, d in product(range(2), repeat=4):
            frame = f"00{a}1{u}{c}{d}0"
            at = cell(frame, 2)
            later = cell(frame, 3)
            self.assertEqual(at.old ^ later.old, 1)
            self.assertEqual((at.code, at.raw), (later.code, later.raw))
            self.assertEqual(at.old ^ at.toggle, int(a+u+at.raw >= 2))
            self.assertEqual(at.enabled, c != u and (c, d) != (0, 1))

    def test_uninitialized_second_tap(self):
        _, runs, dates = replay(backend="python")
        self.assertEqual(runs[0], runs[1])
        self.assertEqual(runs[0], (("T", ".", "H", "."), ("..", ".H", "..", "T.")))
        self.assertEqual(dates, ((118, 1025, ".", "H"),))

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the compiled inputs")
    def test_earlier_program(self):
        _, runs, dates = replay(compiled=True)
        self.assertEqual(runs[0], runs[1])
        self.assertEqual(dates, ((118, 8193, ".", "H"),))
