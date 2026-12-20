"""Direct cones, an independent prefix jump and a literal tag interpreter."""
import unittest
from itertools import product
from research.general.ring_scan.ring_scan import bits, direct, pack, passes, text
from research.track.beacon_growth.track_beacon_growth import closure
from research.track.beacon_launch.track_beacon_launch import (
    LOAD, X_PINS, Y_PINS, compare, cone, early, first_hit, late, material, pins, width,
)


class BeaconLaunch(unittest.TestCase):
    def test_early(self):
        self.assertEqual(len(set(LOAD + (16,))), 13)
        self.assertEqual(len(set(X_PINS + (26,))), 33)
        self.assertEqual(len(set(Y_PINS + (3,))), 49)
        for a, b in product(range(2), repeat=2):
            entries = list(early(a, b))
            self.assertEqual([len(w) for w, _ in entries], [12, 12*a+36*b, 32*a*b])
            self.assertEqual([p for _, p in entries], [0, 4, 4*int(a == b)])

    def test_alarm(self):
        for a, b, h in [(0, 0, 91), (0, 1, 49), (1, 0, 69), (1, 1, None)]:
            self.assertEqual(first_hit(a, b, 512), h)
        rows = list(cone(1, 1, 512))
        self.assertEqual(text(r[0] for r in rows[:512]), '1110' * 128)
        self.assertEqual(pack(rows[6][i] for i in range(1, 14)), 429)
        self.assertIn(429, closure()[2])

    def test_diagnostic(self):
        self.assertEqual(first_hit(1, 1, cut=True), 81)
        x = material(1, 1, 116)
        y = material(1, 1, 116, True)
        self.assertEqual(pack(x) ^ pack(y), 1 << 14)
        for n in (1, 5):
            for stage in (False, True):
                word, flag, phase = late(1, 1, n, stage, True)
                self.assertEqual((set(word), flag, phase), ({'0'}, 0, 0))

    def test_literal_comparison(self):
        for a, b in product(range(2), repeat=2):
            self.assertEqual(len(list(compare(a, b, 10))), 10)
        alternative = list(compare(1, 1, 10, True))
        self.assertEqual(alternative[1:], list(compare(0, 1, 10))[1:])

    def test_ray_schedule(self):
        for stage in (False, True):
            pos = list(pins(13, stage))
            self.assertEqual(sorted(set(pos)), pos)
            self.assertLess(max(pos), width(13, stage))
            self.assertEqual(len(pos), (48 if stage else 16)*13)
        for a, b, cut in [(0, 0, False), (0, 1, False), (1, 0, False),
                          (1, 1, False), (1, 1, True)]:
            m = material(a, b, 15, cut)
            for lag in (11, 12):
                self.assertEqual(bits(direct(pack(m), 15, (1 << 15)-lag), 15), passes(m, lag))


if __name__ == '__main__':
    unittest.main()
