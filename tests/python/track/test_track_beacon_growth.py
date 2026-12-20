"""Checks of the unedited gate, its separate cut and the observation schedule."""
from itertools import product
import unittest

from research.general.grid_wire.grid_wire import run
from research.general.ring_scan.ring_scan import bits, direct, pack, passes
from research.track.beacon_growth.track_beacon_growth import (
    WEST, closure, pins, sample, seed, source, start, trace,
)


class BeaconGrowth(unittest.TestCase):
    def test_gate(self):
        for a, b in product(range(2), repeat=2):
            at = seed(a, b)
            self.assertEqual((at(4), at(6)), (a, b))
            self.assertEqual([at(i) for i in range(-6, 1)], [1, 1, 1, 1, 1, 0, 1])
            actual, pairs = trace(a, b, 300)
            self.assertEqual(actual, a & b)
            self.assertNotIn((0, 0), pairs[:8])
            if a & b:
                self.assertNotIn((0, 0), pairs)
                self.assertEqual(''.join(str(v) for _, v in pairs[:300]), '1110' * 75)
            else:
                self.assertEqual(pairs[8], (0, 0))

    def test_closed_set(self):
        self.assertEqual(tuple(map(len, closure())), (36, 36, 40, 37))
        for t, w in enumerate(WEST):
            pattern = bits(w, 7)
            self.assertNotEqual(w & 3, 0)
            self.assertEqual(bits(WEST[(t+1) % 4], 7),
                             tuple(pattern[(j+1) % 7] ^ (pattern[j] | pattern[j-1])
                                   for j in range(7)))

    def test_direct(self):
        for a, b in product(range(2), repeat=2):
            z = list(run(seed(a, b), 2, -80, 15))[2]
            self.assertEqual(z.read(15, 96), start(a, b, 96))
            for w in (12, 15):
                init = start(a, b, w)
                for lag in (4, 5):
                    self.assertEqual(bits(direct(pack(init), w, (1 << w) - lag), w),
                                     passes(init, lag))

    def test_source_and_clearing(self):
        for a, b in product(range(2), repeat=2):
            for k, y, tape, phase, _ in source(a, b, 8):
                if not (a and b) and k < 7:
                    continue
                n = 2 << k
                word, cursor = sample(a, b, n, y)
                self.assertEqual((word if '1' in word else '', cursor), (tape, phase))
                self.assertEqual(len(word), n * (48 if y else 16))
        for y in (False, True):
            pos = pins(y)
            self.assertEqual(tuple(sorted(set(pos))), pos)
            self.assertLess(max(pos), 48 + (672 if y else 224))

    def test_intervention(self):
        self.assertEqual(trace(1, 1, cut=True)[1][8], (0, 0))
        self.assertEqual(pack(start(1, 1, 80)) ^ pack(start(1, 1, 80, True)), 1 << 11)
        for y in (False, True):
            raw, phase = sample(1, 1, 73, y, True)
            self.assertEqual((set(raw), phase), ({'0'}, 0))

    def test_gap_before_seven(self):
        # Emptiness at round six would be a wrong answer on this input.
        self.assertTrue(list(source(1, 0, 7))[-2][2])
        self.assertNotIn('1', sample(1, 0, 128, False)[0])


if __name__ == '__main__':
    unittest.main()
