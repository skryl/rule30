import unittest

from research.coupler.stripe_dock.coupler_stripe_dock import (
    compare, install, long_count, period, scan,
)
from research.general.orbits.orbits import EXE


class DockTests(unittest.TestCase):
    def test_early(self):
        for a, b in [(0, None), (None, 0), (0, 0), (0, 1), (1, 0)]:
            with self.subTest(a=a, b=b):
                observed = compare(a, b, "python")[1]
                self.assertEqual(observed, compare(a, b)[1])
                self.assertEqual(observed[2], 8 if a != 0 else 4)

    def test_single_change(self):
        x, y = install(), install(1)
        self.assertEqual([j for j in range(-55, 12400) if x[j] != y[j]], [12322])
        self.assertEqual(period(0), 2048)

    def test_independent_count(self):
        for m in [0, 1, 3, 9]:
            self.assertEqual(long_count(m), 6+6*m)

    def test_first_match_only(self):
        self.assertEqual(scan(["111111", "111010", "010010"]), (1, "111010", 8))

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for long waits")
    def test_idle_period_and_late(self):
        self.assertIsNone(compare()[1])
        self.assertEqual(compare(1, 1)[1], (6164, "010010", 4))
        self.assertEqual(compare(2, 1)[1], (6164, "111010", 8))
        self.assertEqual(compare(2, None)[1], (12308, "010010", 4))
