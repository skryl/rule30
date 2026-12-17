from unittest import TestCase

from research.copper_guard.compact.copper_guard_compact import ENDS, geometry, scan, verify


class TestGuardCompact(TestCase):
    def test_all_incoming_pairs(self):
        self.assertEqual(verify(), ENDS[1:-1]+(158,))
        with self.assertRaises(AssertionError):
            scan(29, 0, 7)

    def test_allowance(self):
        for t in range(10000):
            n, due = geometry(t)
            for r in range(max(0, t-17), t+1):
                self.assertLess(4*(r//17)+r%17, n)
                self.assertEqual((4*(r//17)+r%17-r) % 13, 0)
            self.assertLessEqual(17*due, 533*t+38505)
            if t >= 8192:
                self.assertLess(4*due, 130*t+201)
        with self.assertRaises(ValueError):
            geometry(-1)
