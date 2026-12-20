"""Charged population growth and the 0/1 valuation tester."""
from unittest import TestCase

from research.bobbin.logic_return.bobbin_logic_return_fold import drive, sweep
from research.bobbin.logic_return.bobbin_logic_return_rebase import replay
from research.bobbin.logic_return.bobbin_logic_return_tail_resonance_quotient import (
    HISTORY, UNIT, State,
)


class TestRebase(TestCase):
    def test_scaling(self):
        for m, clock in enumerate(HISTORY, start=1):
            out, image = drive(clock, "2")
            self.assertEqual(out, clock)
            for p in range(5):
                self.assertEqual(sweep(p, image), sweep(p, UNIT*m))
            self.assertEqual(drive(clock, "2"*7), (clock, image*7))

    def test_live_arms(self):
        # Both runs use the same depth-three program. Only the first
        # input is a promised power of five. The second checks the
        # other terminal on the shortest possible path.
        a = replay(3, 5)
        self.assertEqual(a.digits, "011")
        self.assertEqual(a.sweeps, 199)
        self.assertEqual(a.bits, 3_531_113_493_880_168_545)
        self.assertEqual(a.commands, 19_234_864_359_322_685_450)
        self.assertEqual(a.state, State(0, ()))
        b = replay(3, 26)
        self.assertEqual(b.digits, "101")
        self.assertEqual(b.sweeps, 173)
        self.assertEqual(b.bits-a.bits, 30*(26-5))
        self.assertEqual(b.state, State(0, (0,)))

    def test_invalid(self):
        for d, n in ((0, 5), (1, -1), (1, 2), (1, 5)):
            with self.assertRaises(ValueError):
                replay(d, n)
