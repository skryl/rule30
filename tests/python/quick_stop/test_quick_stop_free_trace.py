import unittest

from research.quick_stop.overview.quick_stop import SEED
from research.quick_stop.free.quick_stop_free import ARMED, LATE, choose
from research.quick_stop.free_trace.quick_stop_free_trace import Reading, armed, replay, status, validate


class TraceTests(unittest.TestCase):
    def test_basics(self):
        validate()
        with self.assertRaises(ValueError):
            armed(15)
        with self.assertRaises(ValueError):
            replay(cycles=0)
        with self.assertRaises(ValueError):
            replay(cycles=2, radius=8)
        with self.assertRaises(ValueError):
            status("0000")
        self.assertTrue(status("00101110000"))
        self.assertFalse(status("00101110001"))

    def test_repeated(self):
        self.assertEqual(replay(SEED, 45, "python", 20), Reading(*([None]*7)))
        self.assertEqual(replay(LATE, 130, "python"),
                         Reading(1385, 1387, 1388, 1389, 1390, 1391, 1386))

    def test_first(self):
        self.assertEqual(replay(14, 1, "python"), Reading(10, None, None, None, None, None, None))
        self.assertEqual(replay(14, 2, "python"), Reading(10, 12, 13, 14, 15, 16, 11))
        self.assertEqual(replay(14, 8, "python"), Reading(10, 12, 13, 14, 15, 16, 11))

    def test_all_inputs(self):
        seen = {}
        for z in range(128):
            r = replay(ARMED | (z << 20), 8, "python", 8, seen)
            if choose(z):
                self.assertEqual(r.break_at, 11*choose(z)+10)
            else:
                self.assertTrue(r.break_at is None or r.break_at >= 43)
        self.assertEqual(set(seen.values()), {(i, r) for i in range(9) for r in range(11)})
