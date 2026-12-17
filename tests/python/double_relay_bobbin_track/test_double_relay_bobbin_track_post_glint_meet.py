"""Literal two-operand flights, one intervention and recurring local readout."""
from itertools import product
import unittest

from research.double_relay_bobbin_track.post_glint.double_relay_bobbin_track_post_glint import background, hits
from research.double_relay_bobbin_track.post_glint_meet.double_relay_bobbin_track_post_glint_meet import point, replay, seed, stock
from research.general.rule30.rule30 import Row


class Meeting(unittest.TestCase):
    def test_only_two_literal_bits(self):
        for t in (4, 8, 22):
            p = point(t)
            shared = seed(t, p, 0, 0)
            for a, b in product((0, 1), repeat=2):
                row = seed(t, p, a, b)
                self.assertEqual(row.left, shared.left)
                self.assertEqual(row.right, "0")
                self.assertEqual(row.start, shared.start)
                delta = [i for i in range(p + t + 1) if row[i] != shared[i]]
                self.assertEqual(delta, ([p - t + 2] if b else []) + ([p + t] if a else []))

    def test_all_flights(self):
        for t in (4, 6, 10, 24, 100):
            for p in (point(t, 2), 28 * ((21 * t + 9) // 28 + 1)):
                for a, b in product((0, 1), repeat=2):
                    row = seed(t, p, a, b)
                    for flip in (False, True):
                        end = 2 * (p + t) + 100
                        h = replay(row, t, p, end, flip)
                        self.assertEqual(h.paths, ((a, b),) * (t - 1))
                        self.assertEqual(h.crossing, (1, 1 - b, a ^ b))
                        self.assertEqual(h.generated, a & b)
                        d = p + t - 9 + 7 * ((a & b) ^ flip)
                        self.assertEqual(h.reports[0], d)
                        # For each restart, check the proposed worst case
                        # immediately after a preceding report.
                        for left, right in zip(h.reports, h.reports[1:]):
                            self.assertLessEqual(right + d, 2 * (left + 1) + 27)
                        self.assertGreater(2 * (h.reports[-1] + 1) + 27, end + d)

    def test_against_direct_cones(self):
        for t in (4, 8, 16):
            p = point(t)
            ticks = p + t + 80
            for a, b in product((0, 1), repeat=2):
                row = seed(t, p, a, b)
                plain = replay(row, t, p, ticks)
                self.assertEqual(list(plain.reports), hits(row, ticks))
                remain = ticks - t
                y = list(list(row.cone(-remain, 9 + remain, t))[-1])
                self.assertEqual(y[:remain + p], [background(i) for i in range(-remain, p)])
                self.assertEqual(y[remain + p], a & b)
                y[remain + p] ^= 1
                altered = Row("".join(map(str, y)), -remain)
                expected = [t + j for j in hits(altered, remain)]
                self.assertEqual(list(replay(row, t, p, ticks, True).reports), expected)

    def test_short_or_misaligned(self):
        for t, p in ((2, 280), (5, 280), (4, 84), (4, 281)):
            with self.assertRaises(ValueError):
                stock(t, p)
        with self.assertRaises(ValueError):
            replay(seed(8, 252, 0, 0), 8, 252, 265)


if __name__ == "__main__":
    unittest.main()
