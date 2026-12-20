"""Terminal branches on one fixed controller at arbitrary quotient sizes."""
import unittest

from research.bobbin.logic_return.bobbin_logic_return_tail_trio_end import DROP, replay
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


class Terminal(unittest.TestCase):
    def test_erasure(self):
        clock = tuple(map(int, DROP))
        for count in [0, 1, 4, 100]:
            self.assertEqual(drive(clock, (2,)*count), (clock, ()))

    def test_exhaustion(self):
        for count, stop in [(26, True), (29, False), (5*10**15+1, True)]:
            report = replay(count)
            self.assertEqual((report.stop, report.sweeps), (stop, 98))

    def test_composition(self):
        report = replay(18, 2)
        self.assertEqual((report.stop, report.sweeps, report.calls), (True, 196, 2))

    def test_promises(self):
        for n, k in [(7, 1), (3, 2), (18, 1), (1, -1)]:
            with self.assertRaises(ValueError):
                replay(n, k)
