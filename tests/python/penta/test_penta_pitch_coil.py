"""Tests for the input preload and a stationary folded Pitch wire."""
import unittest

from research.compass.four_signed.compass_four_signed import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.penta.pitch_coil.penta_pitch_coil import Trace, example, location, replay


class Coil(unittest.TestCase):
    def test_map(self):
        for D, N in ((3, 6), (4, 7), (5, 11), (120, 6)):
            high = 21*D*N-9
            holes = [location(D, N, n) for n in range(-40, high+1)]
            self.assertEqual(len(holes), len(set(holes)))
            self.assertTrue(all(0 <= a < 4 for _, a in holes))
            self.assertTrue(all(abs(x-y) <= 1 for (x, _), (y, _) in zip(holes, holes[1:])))
            self.assertEqual(location(D, N, high), (0, 0))
            self.assertEqual(location(D, N, high-105*D), (0, 2))
            self.assertEqual(location(D, N, -18), (-19, 3))

    def check(self, D, initial, bits, mask="1"):
        N, P = len(initial), 21*D
        result = replay(D, initial, bits, mask)
        hits = [k for k, b in enumerate(bits) if b == mask[k % len(mask)] == "1"]
        self.assertEqual(result.admitted, [D*j for j, b in enumerate(initial) if b == "1"] +
                         [D*(N+k) for k in hits])
        self.assertEqual(result.first, [9+P*k for k in hits])
        self.assertEqual(result.second, [9+P*(k+5) for k in hits])
        self.assertEqual(result.chimes, [9+P*k for k in hits if k-5 in hits])
        return result

    def test_safe(self):
        self.check(3, "100000", "")
        self.check(4, "101100000", "1011110001101", "1001")
        self.check(5, "111100000", "10001000010000101")
        self.check(13, "0100000", "0000000")
        self.assertEqual(len(self.check(3, "100000", "1"*12).chimes), 7)

    def test_unsafe(self):
        self.assertEqual(replay(3, "010000", "1").chimes, [9])
        self.assertEqual(replay(3, "100000", "1").chimes, [])

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build both fast runners")
    def test_marked(self):
        self.assertEqual(example(), Trace([0, 1200, 1800, 3000], [10089, 22689, 47889],
                                          [22689, 35289, 60489], [22689]))

    def test_bad(self):
        for args in ((2, "000000", "1"), (3, "10000", "1"), (3, "100000", "x"),
                     (3, "00000x", "1"), (3, "100000", "1", "")):
            with self.assertRaises(ValueError):
                replay(*args)
