"""Return periods and the first tie of a bounded far scan."""

import unittest

from research.coupler.stripe_select import coupler_stripe_rise_limit as limit


class Limit(unittest.TestCase):
    def test_ranks(self):
        self.assertEqual(limit.ranks(16), [15, 18, 19, 22, 23])

    def test_known_times(self):
        table = [15, 18, 19, 22, 23]
        for d, s, expected in [
                (16, 1, [393224, 655368, 917512, 1179656]),
                (17, 2, [524297, 786441, 1048585, 1310729]),
                (21, 2, [1310731]), (21, 6, [])]:
            self.assertEqual(limit.schedule(table, d, s).alarms(10), expected)

    def test_spacing(self):
        for d in [16, 17, 20, 21]:
            for n in range(1, 3):
                schedule = limit.schedule([15, 18, 19, 22], d, n)
                ticks = schedule.alarms(39)
                self.assertTrue(ticks)
                self.assertEqual(ticks[0], (n+schedule.stride)*limit.PERIOD+(d+1)//2)
                self.assertTrue(all(v-u == schedule.stride*limit.PERIOD
                                    for u, v in zip(ticks, ticks[1:])))

    def test_reject(self):
        for d, s in ((14, 1), (18, 2), (17, 3), (20, 2), (16, 0)):
            with self.assertRaises(ValueError):
                limit.schedule([15, 18, 19], d, s)
        with self.assertRaises(ValueError):
            limit.verify(15)
        with self.assertRaises(ValueError):
            limit.ranks(0)
        with self.assertRaises(AssertionError):
            limit.ranks(2, 16)
