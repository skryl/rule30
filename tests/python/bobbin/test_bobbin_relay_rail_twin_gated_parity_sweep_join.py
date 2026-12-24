"""Bounded motion and independent contact on unmodified orbits."""

import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_sweep_join as joined


class JoinTests(unittest.TestCase):
    def test_local_guide(self):
        for m in [None, *range(27)]:
            for w in range(32):
                dx, state = joined.pilot(m, w)
                self.assertTrue(-4 <= dx <= 1)
                self.assertTrue(state is None or 0 <= state <= 26)
                if m is None:
                    self.assertEqual((dx, state), (1, None))

    def test_local_reader(self):
        for raw in range(1 << 14):
            dx, state, event = joined.reader("wait", f"{raw:014b}", None)
            self.assertTrue(-4 <= dx <= 4)
            self.assertEqual(state == "wait", event is None)
        for p in range(2):
            for state in range(32):
                for w in range(32):
                    dx, after, i = joined.reader((p, state), None, w)
                    self.assertTrue(-4 <= dx <= 4)
                    if after == "ride":
                        self.assertEqual(dx, 1-i)
        self.assertEqual(joined.reader("ride", None, None), (1, "ride", None))

    def test_gap(self):
        miss = joined.verify(3, 0, 1)
        self.assertIsNone(miss.meeting)
        self.assertEqual(miss.gap, 1)
        for w, j, c in [(3, 6, 1), (4, 14, 0)]:
            fired = joined.verify(w, j, c)
            self.assertIn(fired.meeting, (fired.scan, fired.scan+1))
            self.assertEqual(fired.gap, 0)
            self.assertLess(fired.lock, fired.alert)

    def test_alignment(self):
        for w, (k, m) in joined.LAYOUTS.items():
            self.assertEqual((155*k+189*m+696) % (4 << w), 1 << w)
        with self.assertRaises(ValueError):
            joined.compact(3, 8, 1)


if __name__ == "__main__":
    unittest.main()
