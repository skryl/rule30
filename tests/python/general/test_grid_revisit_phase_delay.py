"""Stationary first report on the phase-delay register."""

import unittest

from research import REPO_ROOT
from research.general.grid_revisit import grid_revisit_phase_delay as delay
from research.general.grid_revisit import grid_revisit_phase_delay_scan as scan


class Delay(unittest.TestCase):
    def test_reproducible(self):
        source = REPO_ROOT / "Rule30" / "GridRevisitPhaseDelayScanCheck.lean"
        self.assertEqual(scan.lean(), source.read_text())

    def test_common_stock_and_separate_slots(self):
        base, a, b, both = (delay.install(x, y) for x in "01" for y in "01")
        self.assertEqual(len(base.left), 169422)
        self.assertEqual(len(base.data), 1194+119*5736+20)
        for row in (a, b, both, delay.install("", "")):
            self.assertEqual((row.left, row.start, row.data[:1194], row.right),
                             (base.left, -1194, base.data[:1194], "0"))
        w, x, y, z = (int(r.data, 2) for r in (base, a, b, both))
        self.assertTrue(w ^ x)
        self.assertTrue(w ^ y)
        self.assertEqual((w ^ x) & (w ^ y), 0)
        self.assertTrue(w ^ x ^ y ^ z == 0)

    def test_empty_prefix(self):
        r = delay.replay("", "", backend="python", returns=0)
        self.assertEqual((r.ticks, r.samples, r.result, r.initial),
                         (500, 501, 1, "11101010101011101"))

    def test_live_return(self):
        a = delay.replay("", "", returns=3)
        b = delay.replay("", "", returns=3, flip=True)
        self.assertEqual((a.ticks, a.initial), (b.ticks, b.initial))
        self.assertEqual(a.later, (0, 1, 0))
        self.assertEqual(b.later, (1, 0, 1))

    def test_errors(self):
        with self.assertRaises(ValueError):
            delay.install("x", "1")
        with self.assertRaises(ValueError):
            delay.install("01", "1")
        with self.assertRaises(ValueError):
            delay.replay("", "", returns=-1)


if __name__ == "__main__":
    unittest.main()
