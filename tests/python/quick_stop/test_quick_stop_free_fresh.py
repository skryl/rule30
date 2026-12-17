import unittest
from itertools import product

from research.general.orbits.orbits import sample
from research.quick_stop.overview.quick_stop import SEED, tick
from research.quick_stop.free.quick_stop_free import install
from research.quick_stop.free_fresh.quick_stop_free_fresh import board, pull, replay, validate


class FreshTests(unittest.TestCase):
    def test_certificates(self):
        low, high = validate()
        self.assertEqual(low, (57344, 28096, 11809, 4900, 3030, 2207, 1659,
                               1123, 772, 256, 169, 130, 84, 0))
        self.assertEqual(high, (24576, 8212, 3651, 1836, 1373, 1121, 968, 418, 199, 7, 0))

    def test_mask_against_direct_rule(self):
        for n in range(1, 8):
            size = 1 << n
            for target, c in product(range(size), (0, 1)):
                direct = sum(1 << z for z in range(size)
                             if any(tick(z | h << n, c) % size == target for h in (0, 1)))
                self.assertEqual(pull(1 << target, n, c), direct)

    def test_initial_cells(self):
        base = board(0, 0)
        self.assertEqual(base.bit_length(), 337)
        for a, b in product((0, 1), repeat=2):
            z = board(a, b)
            self.assertEqual((z >> 25 & 1, z >> 252 & 1), (1-a, b))
            self.assertEqual(z ^ base, (a << 25) | (b << 252))

    def test_gate(self):
        for a, b in product((0, 1), repeat=2):
            result = replay(a, b, backend="python")
            self.assertEqual(result.stop, 1286 if a and b else None)
            if a and b:
                self.assertEqual((result.launch, result.operand), (114, 125))
                self.assertEqual(result.distinct_misses, 16)

    def test_later_intervention(self):
        left = install(SEED)
        right = install(SEED ^ (1 << 513))
        windows = [(t, 0, 206) for t in range(309)]
        self.assertEqual(sample(left, windows, "python"), sample(right, windows, "python"))
        for a, b in product((0, 1), repeat=2):
            result = replay(a, b, contact=True, backend="python")
            self.assertEqual(result.stop, 1583 if a and b else None)
            if a and b:
                self.assertEqual((result.launch, result.operand), (141, 125))
