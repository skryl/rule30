import unittest

from research.quick_stop.overview.quick_stop import SEED
from research.quick_stop.free.quick_stop_free import LATE, choose
from research.quick_stop.free_lead.quick_stop_free_lead import CODES, LEFT, RIGHT, replay
from research.quick_stop.free_map.quick_stop_free_map import key


class EarlyWarning(unittest.TestCase):
    def test_markers(self):
        self.assertTrue(all(d not in RIGHT * 2 for d in CODES))
        self.assertNotIn(RIGHT, (RIGHT * 2)[1:-1])
        self.assertEqual(len(LEFT), 11)

    def test_all_operands(self):
        for i in range(128):
            result = replay(key(i), 16, "python")
            if choose(i) == 2:
                self.assertEqual((result.word, result.lead, result.stop), ("11100", 5, 32))
            elif choose(i) == 3:
                self.assertEqual((result.word, result.lead, result.stop), ("01101", 8, 43))
            else:
                self.assertIn(result.word, (None, "11100"))

    def test_late(self):
        r = replay(LATE, 124)
        self.assertEqual((r.word, r.lead, r.forecast, r.stop), ("11100", 1358, 1385, None))
        s = replay(LATE, 160)
        self.assertEqual((s.lead, s.stop), (1358, 1385))

    def test_silent(self):
        r = replay(SEED, 180)
        self.assertIsNone(r.lead)
        self.assertIsNone(r.forecast)
        self.assertIsNone(r.stop)

    def test_cycles(self):
        with self.assertRaises(ValueError):
            replay(SEED, 0)
