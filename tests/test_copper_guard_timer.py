from unittest import TestCase

from research.copper_guard.beacon.copper_guard_beacon import direct as parsed
from research.copper_guard.timer.copper_guard_timer import direct, duration, exhaustive, multiplier
from research.general.orbits.orbits import EXE


class TestGuardTimer(TestCase):
    def test_finite_scale(self):
        self.assertEqual(exhaustive(), 20440)
        self.assertIsNone(multiplier(0, 5, 1))
        self.assertEqual(multiplier(0, 7, 0), (4, 1))

    def test_correction(self):
        for k in range(12):
            n = 15 << k
            a = duration(k, n, 0, 0, "")
            b = duration(k, n, 0, 1, "")
            self.assertEqual(abs(a-b), 4 << k)
            self.assertEqual(a % (4 << k), 3 << k)
            self.assertIsNone(duration(k, 5 << k, 1, 0, ""))

    def test_physical_schedule(self):
        name, count, edits, records = direct(native=EXE.is_file())
        self.assertTrue(name)
        self.assertEqual((count, edits), (50, 72))
        original = parsed()[2]
        for run, (heads, dates) in zip(records, original):
            self.assertEqual(tuple(a.strobe for a in run), dates)
            self.assertEqual("".join(str(a.head) for a in run), heads)
        self.assertEqual(len(records[3]), 1)
        self.assertIsNone(records[3][0].probe)
        self.assertIsNone(records[3][0].wait)
        self.assertIsNone(records[0][-1].wait)
        self.assertTrue(all(a.wait for a in records[2]))
