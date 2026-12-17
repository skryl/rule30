import unittest
from itertools import product

from research.double_relay_bobbin_track.quiet_anchor_four.double_relay_bobbin_track_quiet_anchor_four import (
    GAP, branch, data, physical, reduced, seek
)


class AnchorFourTest(unittest.TestCase):
    def test_same_horizon(self):
        for n, z in product((0, 1, 4, 32), (0, 1)):
            rows = {(a, b): branch(n, z, a, b) for a, b in product((0, 1), repeat=2)}
            self.assertEqual({q.commands for q in rows.values()}, {156+12*n})
            self.assertEqual({q.middle for q in rows.values()}, {108+4*n})
            self.assertEqual([k for k, v in rows.items() if not v.generated], [(1, z)])
            self.assertEqual(sorted(q.tail_write for q in rows.values()), [0, 32, 32, 32])
            self.assertEqual(rows[0, 1-z].generated, "101101")
            for (a, b), q in rows.items():
                self.assertEqual(q.initial_age-rows[0, 0].initial_age, 510*(a+GAP*b))

    def test_every_small_anti_word(self):
        for p in (2, 4, 8):
            for v in range(1 << p):
                def f(i):
                    return ((v >> (i % p)) ^ (i//p)) & 1
                for d in range(1, p):
                    if p % (2*d):
                        continue
                    i, z = seek(f, p, d)
                    self.assertLess(i, 2*p)
                    for a, b in product((0, 1), repeat=2):
                        self.assertEqual(f(i+a+d*b), not (a and b == z))

    def test_reduced_rank(self):
        rows = list(physical())
        self.assertEqual(len(rows), 4)
        self.assertEqual({v.capture[:2] for *_, v in rows}, {(105, 5583)})
        self.assertEqual({v.report[:2] for *_, v in rows}, {(73, 5551)})
        self.assertEqual([(a, b) for z, a, b, v in rows if v.first is not None], [(1, 0)])
        for z, a, b, v in rows:
            self.assertEqual((v.first, v.forced),
                             (14077, None) if a and b == z else (None, 14077))

    def test_limits(self):
        with self.assertRaises(ValueError):
            data(-1, 0, 0, 0)
        with self.assertRaises(ValueError):
            data(0, 2, 0, 0)
        with self.assertRaises(ValueError):
            seek(lambda i: 0, 8, 2)
        with self.assertRaises(ValueError):
            list(reduced(4, 3))


if __name__ == "__main__":
    unittest.main()
