"""Control and physical carry checks for the moving arithmetic register."""

import unittest

from research.double_tape.probe_wheel.double_tape_probe_wheel import STEP, install, observe
from research.general.orbits.orbits import EXE


class Wheel(unittest.TestCase):
    def test_polarity_edit(self):
        for v in range(8):
            a, b = [install(1, v, p) for p in (0, 1)]
            self.assertEqual([i for i in range(-10, -2) if a[i] != b[i]], [-9])
            self.assertEqual(a.data[8:], b.data[8:])

    def test_validation(self):
        for args in ((-1, 3), (0, 8), (1, 0, 2)):
            with self.assertRaises(ValueError):
                install(*args)
        for edit in ((1, -7), (0, -11), (0, -6)):
            with self.assertRaises(ValueError):
                observe(install(1, 0), 1, edits=[edit])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_all_codes(self):
        for p in (0, 1):
            for a in range(8):
                row = install(1, a, p, left="011", tail="101")
                first, second = observe(row, 1)
                self.assertEqual((first.amount, first.plus), (a, bool(p)))
                self.assertEqual((second.tick, second.amount), (STEP, (a+(3 if p else -1)) % 8))
                self.assertEqual(second.low, second.amount % 4)
                self.assertTrue(second.zero)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_four_bit_intervention(self):
        x = install(1, 1)
        for m in range(16):
            edits = [(0, j-10) for j in range(4) if m >> j & 1]
            a, b = observe(x, 1, edits=edits)
            self.assertEqual(a.intermediate, 3 ^ m)
            self.assertEqual(b.amount >> 2, (a.intermediate & 1) ^ a.wire)
            self.assertEqual(b.plus, bool(m & 2))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_repeat(self):
        row = install(3, 1)
        natural = observe(row, 3)
        edited = observe(row, 3, edits=[(0, -7), (1, -9)])
        self.assertEqual([s.amount for s in natural], [1, 0, 7, 6])
        self.assertEqual([s.amount for s in edited], [1, 5, 0, 3])
        self.assertEqual([s.plus for s in edited], [False, False, True, True])
