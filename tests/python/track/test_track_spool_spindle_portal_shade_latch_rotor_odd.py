from itertools import product
from unittest import TestCase, skipUnless

from research.general.orbits.orbits import EXE
from research.track.spool.spindle_portal_shade_latch_rotor_odd import COPIES, install, replay


class OddRotorTest(TestCase):
    def test_projection(self):
        low = install(0, 0, 0)
        for a, b, c in product(range(2), repeat=3):
            row = install(a, b, c)
            self.assertEqual((row.start, row.left, row.right), (-59, low.left, "0"))
            self.assertEqual(len(row.left), 16)
            diff = set(COPIES if c else ())
            if a:
                diff.add(-2)
            if b:
                diff.add(-6)
            changed = {j for j in range(-59, 1) if row[j] != low[j]}
            self.assertEqual(changed, diff)
            self.assertTrue(all(row[j] for j in diff))

    @skipUnless(EXE.is_file(), "build orbit_fast for full replays")
    def test_autonomous_complement(self):
        for a, b, c in product(range(2), repeat=3):
            _, visits = replay(a, b, c, 512)
            x, y = a ^ c, b ^ c
            for v in visits:
                self.assertEqual(v, (x, y, ((5, 1), (3, 7))[y][x]))
                x ^= 1-y

    def test_invalid(self):
        with self.assertRaises(ValueError):
            install(0, 2, 0)
        with self.assertRaises(ValueError):
            replay(0, 1, 0, -1)
