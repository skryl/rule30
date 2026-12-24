"""Arithmetic checks for the spatial and temporal translation of Mate stock."""

import unittest

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_mate_copy import (
    corridor, rows,
)


class CopyTest(unittest.TestCase):
    def test_grid(self):
        for d in (1, 4326):
            for i in (0, 17, 10**29):
                for m in (1, 37, 10**32):
                    deadline = 10**21
                    t, r = corridor(d, i, 0, m, deadline)
                    self.assertGreater(t, deadline)
                    self.assertEqual(t % m, 0)
                    self.assertEqual((r-t) % m, 0)
                    pitch = 42 * 64 * 50000 * d * (d+1)
                    self.assertEqual(t % 370080, 0)
                    self.assertEqual(t//370080 * 543348, r)
                    self.assertEqual(r % (543348*pitch*d), 0)
                    self.assertGreaterEqual(14*(t//370080), pitch*(d+1)*i)

    def test_cone(self):
        for k in (0, 1, 1000, 10**35):
            r, b = 4*k+1, 19
            start = 370080*(r-k) + 15*(b+24671*k)
            middle = 370080*r + 15*b
            self.assertEqual(middle-start, 15*k)
            edge = 407+start-543348*(r-k)
            pin = 408+middle-543348*r-45410
            self.assertLessEqual(pin+k+middle+k-start, edge)

    def test_small(self):
        a, b = rows(1, 0, 64, 512), rows(3, -28, 64, 512)
        self.assertEqual(len(a), 129)
        for (t, x, w), (u, y, v) in zip(a, b):
            self.assertEqual((u-t, y-x, w, v), (740160, -346536, 1025, 1025))
        with self.assertRaises(ValueError):
            rows(0, 0, 1, 1)


if __name__ == "__main__":
    unittest.main()
