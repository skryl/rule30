from itertools import product
import unittest

from research.queue_dial.interval.queue_dial_interval import batch, calibrate, fixture


class Interval(unittest.TestCase):
    def test_all_short_waves(self):
        for rank in (1, 2, 3):
            for values in product((0, 1), repeat=1 << rank):
                word = values+tuple(1-b for b in values)

                def read(i):
                    return word[i % len(word)]

                t = calibrate(read, rank)
                self.assertEqual(tuple(read(t+i) for i in range(3)), (1, 1, 0))

    def test_distinct(self):
        self.assertEqual(batch(2)[2], 8)

    def test_physical(self):
        self.assertEqual(len(list(fixture(rank=3))), 4)
