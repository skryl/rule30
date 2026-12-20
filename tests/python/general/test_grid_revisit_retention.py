"""Check ordinary post-release commands separately from a one-bit diagnostic."""

import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.grid_revisit import grid_revisit_retention as retain
from research.general.orbits.orbits import EXE


class Reference(unittest.TestCase):
    def test_taps(self):
        self.assertEqual(retain.taps(6, "python"), (-3, -4, -5, -11, -12, -15))

    def test_empty_intervals(self):
        with self.assertRaises(ValueError):
            retain.taps(0)
        with self.assertRaises(ValueError):
            retain.check([], "0", span=0)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs orbit_fast and preload_fast")
class Retention(unittest.TestCase):
    def test_all_pairs(self):
        result = retain.check([], "1010")
        self.assertEqual(result.tick, 4839)
        self.assertEqual(result.longest_wait, 4)
        self.assertEqual(set(result.patterns), {f"{n:04b}" for n in range(16)})

    def test_later_commands(self):
        result = retain.check([], "1010", initial=1, m=6, offset=10000)
        self.assertEqual(result.tick, 14344)
        self.assertEqual(result.longest_wait, 2)
        self.assertEqual(set(result.patterns), {f"{n:06b}" for n in range(64)})

    def test_generated_state(self):
        result = retain.check([retain.meter.Job("1")], "1100011", m=3)
        self.assertEqual(result.tick, 90429)
        self.assertEqual(result.patterns, tuple("010 111 001 100 011 110 000 101".split()))

    def test_gate_output_affects_later_writes(self):
        row = retain.meter.install([], "1010", count=16)
        t = 1425 + 714*4 + 17*2 + 12
        j = -970 - 114*4 + 17*2 + 12
        args = (row, t+1024, j+1024, (-5,), 32, "auto")
        _, original, ordinary = retain._receivers(*args)
        _, changed, altered = retain._receivers(*args, flip=(t, j-5))
        self.assertTrue(all(a != b for a, b in zip(original, changed, strict=True)))
        self.assertNotEqual(ordinary, altered)


if __name__ == "__main__":
    unittest.main()
