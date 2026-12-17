import unittest

from research.quick_stop.overview.quick_stop import SEED
from research.quick_stop.free.quick_stop_free import LATE, choose
from research.quick_stop.free_map.quick_stop_free_map import key
from research.quick_stop.free_twenty.quick_stop_free_twenty import Record, replay, validate


class Twenty(unittest.TestCase):
    def test_circuit(self):
        counts = validate()
        self.assertEqual(len(counts), 46)
        self.assertEqual(counts[0], 571536)
        self.assertEqual(counts[-5:], (18, 9, 5, 4, 0))

    def test_all_branches(self):
        for i in range(128):
            record = replay(key(i), 20, "python")
            if record.warning is not None:
                self.assertLess(record.maximum, record.bound)
            if choose(i) == 2:
                self.assertEqual((record.warning, record.site3, record.bound), (5, 32, 80))
            if choose(i) == 3:
                self.assertEqual((record.warning, record.site3, record.bound), (8, 43, 88))

    def test_stable(self):
        self.assertEqual(replay(SEED, 250), Record(None, None, None, None))
        self.assertEqual(replay(LATE, 123), Record(None, None, None, None))

    def test_long(self):
        r = replay(LATE, 500)
        self.assertEqual((r.warning, r.site3, r.bound), (1358, 1385, 80))
        self.assertLess(r.maximum, 80)

    def test_short(self):
        with self.assertRaises(ValueError):
            replay(SEED, -1)
        r = replay(key(3), 1)
        self.assertEqual(r, Record(5, None, 6, 80))
