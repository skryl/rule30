from itertools import product
import unittest

from research.bobbin.logic_affine.bobbin_logic_affine import (
    exponent, mass, result, triples,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


class AffineTests(unittest.TestCase):
    def test_packet_balance(self):
        for block in product(range(5), repeat=3):
            for p in range(5):
                cursor, emitted = send(p, block*5)
                self.assertEqual(cursor, p)
                self.assertEqual(mass(emitted), 0)
                self.assertEqual(emitted.count(3) % 5, mass(block) if 3 in block else 0)

    def test_phase_paths(self):
        self.assertEqual(triples(), 25*125)
        self.assertNotEqual(drive((0, 0), (3, 4)*5)[0], (0, 0))

    def test_minimum_exponent_for_bound(self):
        for h in range(100):
            e = exponent(h)
            self.assertLessEqual(h, e+e//2)
            self.assertGreater(h, e-1+(e-1)//2)

    def test_direct_sweep_lengths(self):
        layout = ((1, 4), (4, 3), (3,), (2, 1, 4), (0,))
        for h, p in product(range(5), repeat=2):
            a, b, base = result(layout, p, h, 0)
            slope = result(layout, p, h, 1)[2] - base
            self.assertGreaterEqual(slope, 0)
            self.assertLessEqual(base, 2**h*4)
            for t in (1, 2, 5):
                self.assertEqual(result(layout, p, h, t), (a, b, slope*t + base))

    def test_reject_negative_counts(self):
        with self.assertRaises(ValueError):
            result((), 0, -1, 0)
        with self.assertRaises(ValueError):
            result((), 0, 3, -1)
