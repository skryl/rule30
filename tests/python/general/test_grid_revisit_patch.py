"""Unedited fresh digits, patch erasure and arbitrary western continuations."""

import itertools
import unittest

from research.general.grid_revisit import grid_revisit_patch as patch
from research.general.orbits.orbits import EXE


class Patch(unittest.TestCase):
    def test_initially_blank(self):
        reg = patch.replay(6, "python")
        self.assertEqual(reg.rays, (-4, -6, -7, -9, -12, -13))
        self.assertEqual(reg.word(0), (0,)*6)
        self.assertEqual(reg.word(63)[:3], (1, 0, 0))

    def test_drive(self):
        reg = patch.replay(6)
        for i in range(6):
            self.assertEqual(patch.drive(reg, i, 1), (0, 1))
            self.assertEqual(patch.drive(reg, i, 2), (1, 0))

    def test_nor_target(self):
        reg = patch.replay(3)
        for k, bit in itertools.product(range(4), range(2)):
            low, mid, _ = reg.word(k)
            self.assertEqual(patch.trial(reg, k, bit, "101"), not (low or mid))

    def test_high_code(self):
        reg = patch.replay(6)
        for k in range(32):
            a = patch.trial(reg, k, 0)
            b = patch.trial(reg, k, 1, "101100")
            self.assertEqual(a, b)

    @unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
    def test_large(self):
        reg = patch.replay(10)
        self.assertEqual(reg.rays[-1], -22)
        self.assertEqual(patch.drive(reg, 9, 1), (0, 1))


if __name__ == "__main__":
    unittest.main()
