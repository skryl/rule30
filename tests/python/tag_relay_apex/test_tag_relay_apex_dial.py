import os
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.tag_relay_apex.dial.tag_relay_apex_dial import CYCLE, LAG, RANK, SPINS, first, identify, replay
from research.tag_relay_apex.overview.tag_relay_apex_return import turn


class ApexDialTest(unittest.TestCase):
    def test_all_dates(self):
        self.assertEqual((LAG, CYCLE), (17122, 273952))
        for label in range(16):
            orbit = [label]
            for _ in range(16):
                orbit.append(turn(SPINS, orbit[-1]))
            self.assertEqual(orbit[-1], label)
            self.assertEqual(sorted(orbit[:-1]), list(range(16)))
            self.assertEqual(orbit.index(5), RANK[label])
            for lap in (0, 1, 10**10):
                self.assertEqual(identify(first(label)+lap*CYCLE), label)

    def test_domain(self):
        for label in (-1, 16):
            with self.assertRaises(ValueError):
                first(label)
        for t in (-1, 0, 2114, 2116, 17122):
            with self.assertRaises(ValueError):
                identify(t)
        with self.assertRaises(ValueError):
            replay(5, 0)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_tickwise(self):
        for label in range(16):
            _, down, up = replay(label, 1, right="0111101110")
            self.assertEqual(down, (2115,) if label == 5 else ())
            self.assertEqual(up, (2115,) if label == 15 else ())

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_full_period(self):
        labels = range(16) if os.getenv("APEX_DIAL_FULL") else (0,)
        for label in labels:
            _, down, up = replay(label, 16, right="110101")
            self.assertEqual(down, (first(label),))
            self.assertEqual(up, (first(turn(SPINS, label)),))


if __name__ == "__main__":
    unittest.main()
