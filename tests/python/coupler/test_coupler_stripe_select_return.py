import unittest
from itertools import product
from research.coupler.stripe_select.coupler_stripe_select_return import (
    Put, Recall, prepare, replay,
)
from research.general.orbits.orbits import EXE


class StripeReturnTests(unittest.TestCase):
    def test_common_boundary(self):
        for p in (0, 1):
            tape = [Recall(p), Put(0, 0)]
            self.assertEqual(len(prepare(tape)), 384)
            for b in (0, 1):
                _, t, frames = replay(tape, b, "python")
                self.assertEqual(t, 196)
                self.assertEqual(frames[0][0], "1")
                self.assertEqual(frames[1][:7], "0111000")
                self.assertEqual(frames[2:6], ("01", "10", "11", "00"))
                self.assertEqual(int(frames[-2][1]), 1 ^ p ^ b)
                self.assertEqual(int(frames[-1][5]), int(frames[0][2]))

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast to check all following writes")
    def test_every_target(self):
        for p, u, v, f, b in product(range(2), repeat=5):
            _, t, frames = replay([Recall(p), Put(u, v, f)], b, tail="101010011")
            self.assertEqual(t, 196)
            self.assertEqual(int(frames[-1][2]), u ^ (1 ^ p ^ b))
            self.assertEqual(int(frames[-1][5]), v ^ p ^ b)

    def test_chained(self):
        for b in (0, 1):
            _, t, frames = replay([Recall(1)]*3+[Put(0, 0)], b)
            self.assertEqual(t, 460)
            self.assertEqual(frames[-1], ("1100011", "1111000")[b])
            self.assertEqual(frames[-2], ("001", "011")[b])

    def test_mixed(self):
        ops = [Put(1, 0, 0), Recall(1, 128, 256), Put(0, 1), Recall(0, 64, 128)]
        for b in (0, 1):
            scalar = replay(ops, b, "python", tail="011011")
            self.assertEqual(scalar[1:], replay(ops, b)[1:])
            self.assertEqual(scalar[1], 712)

    def test_invalid(self):
        for op in [Put(0, 0, 2), Recall(2), Recall(0, 64, 16)]:
            with self.assertRaises(ValueError):
                prepare([op])
        with self.assertRaises(ValueError):
            replay([], 0)
