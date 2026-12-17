import unittest

from research.coupler.rank.coupler_rank import changed, classification, move, partition
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class TestCouplerRank(unittest.TestCase):
    def test_even(self):
        for ticks in (2, 4, 6, 8, 12, 16):
            buckets = partition(10, ticks)
            self.assertTrue(buckets)
            self.assertTrue(all(len(group) == 1 for group in buckets.values()))

    def test_odd(self):
        self.assertEqual(classification(8, 1), 2)
        self.assertIsNone(classification(10, 1))
        self.assertEqual(changed(8, 1), changed(10, 1))

    def test_distance_three(self):
        for word, next_site in ((0x80000, 4), (0x80200, 7)):
            self.assertEqual(changed(word, 32), 10)
            self.assertEqual(changed(word, 64), next_site)
            self.assertIsNone(classification(word, 32))
            for backend in ("auto", "python"):
                row = Row(f"{word:020b}"[::-1], 0)
                times = (0, 16, 32, 64, 128)
                _, raw = sample(row, [(t, t, 20) for t in times], backend)
                self.assertEqual([int(bits[::-1], 2) for bits in raw],
                                 [move(word, t) for t in times])
