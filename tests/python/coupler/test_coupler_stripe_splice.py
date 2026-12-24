import unittest
from itertools import product

from research.coupler.stripe_splice.coupler_stripe_splice import readback, replay, toggle


class SpliceTests(unittest.TestCase):
    def test_registers(self):
        for r, s, k, m in product(range(4), range(1, 4), [1, 4], [0, 3]):
            with self.subTest(receiver=r, command=s, k=k, m=m):
                _, bit, delay, _ = replay(r, k, m, s, "2103")
                expected = (r & 1) ^ ((r >> 1) | (s & 1))
                self.assertEqual((bit, delay), (expected, 4+4*expected))

    def test_single_toggle(self):
        for k, m in [(1, 0), (7, 12), (15, 3)]:
            self.assertEqual(toggle(k, m)[1:], (28+12*m+6*k, 6+6*m, 8, 4))

    def test_reference_backend(self):
        self.assertEqual(replay(3, 2, 1, 1, "02", "python")[1:],
                         replay(3, 2, 1, 1, "02")[1:])

    def test_readback(self):
        for r, s in product(range(4), range(1, 4)):
            readback(r, 3, 2, s, "3012", [0, 1, 18, 29, 100])
