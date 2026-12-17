import unittest

from research.quick_stop.overview.quick_stop import SEED
from research.quick_stop.free.quick_stop_free import LATE, choose
from research.quick_stop.free_map.quick_stop_free_map import key
from research.quick_stop.free_ten.quick_stop_free_ten import replay, validate


class Ten(unittest.TestCase):
    def test_tables(self):
        self.assertEqual(validate(), (304, 155, 1021))

    def test_gate(self):
        for j in range(128):
            d = replay(key(j), 0, "python")
            self.assertEqual(d.ordinary_bit, int(choose(j) == 2))
            self.assertEqual(d.edited_bit, 1-d.ordinary_bit)
            self.assertEqual(d.edited_stop == 32, choose(j) != 2)

    def test_sharp(self):
        for j, t in ((30, 65), (9, 87), (242, 109)):
            d = replay(key(j), 1, "python")
            self.assertEqual((d.first_difference, d.edited_stop), (43, t))
            self.assertEqual((d.ordinary_bit, d.edited_bit), (1, 0))

    def test_neutral(self):
        for k in (0, 1, 17, 72, 501):
            d = replay(SEED, k)
            self.assertEqual(d.edited_stop, 11*k+32)
            self.assertEqual((d.ordinary_bit, d.edited_bit), (0, 1))

    def test_late(self):
        self.assertEqual(replay(LATE, 122).edited_stop, 1374)
        self.assertEqual(replay(LATE, 123).edited_stop, 1407)

    def test_bad_trials(self):
        for z, k in ((SEED, -1), (LATE, 124), (key(3), 1), (0, 0)):
            with self.assertRaises(ValueError):
                replay(z, k)
