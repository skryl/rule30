import unittest

from research.compass.tally.compass_tally import evolve
from research.general.rule30.rule30 import Program
from research.track_pair_read.shift.track_pair_read_shift import previous, replay
from research.track_flag.walk.track_flag_walk import Reader


class ShiftTest(unittest.TestCase):
    def test_inverse(self):
        for n in range(1, 10):
            for row in range(1 << n):
                self.assertEqual(previous(evolve(row, 1), n), row)
        with self.assertRaises(ValueError):
            previous(128, 7)

    def test_after_departure(self):
        for old in (None, *range(8)):
            for marks in range(32):
                for armed in (False, True):
                    reader = Reader(old, marks, armed)
                    self.assertFalse(reader.read(0))
                    self.assertFalse(reader.read(0))

    def test_window(self):
        p = Program(("",))
        positive = replay(p, "", "")
        self.assertEqual(positive.duration, 2116)
        self.assertEqual(positive.quiet_pairs, positive.duration)
        self.assertEqual(positive.count, positive.duration+23)
        self.assertEqual(positive.reports, (positive.duration,))
        self.assertEqual(positive.shifted, ())
        self.assertEqual(positive.final, "011")
        self.assertEqual(positive.shifted_final, "000")
        neg = replay(p, "1", "")
        self.assertLess(neg.quiet_pairs, neg.duration)
        self.assertEqual(neg.reports, ())
        self.assertEqual(neg.shifted, ())

    def test_out_of_range(self):
        with self.assertRaises(ValueError):
            replay(Program(("00",)), "1", "11")
        with self.assertRaises(ValueError):
            replay(Program(("",)), "", "10")
