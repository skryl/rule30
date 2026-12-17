import unittest

from research.general.return_loops.reflect_loop import run
from research.general.rotating_loop.rotating_loop import check
from research.general.round_trip.round_trip import replay


class RoundTrips(unittest.TestCase):
    def test_alarm(self):
        for n in (0, 1):
            row = replay(n, 2, 37)
            self.assertEqual(row["input_site"], 1074*n + 2275)
            self.assertEqual(row["return_tick"], 70*n + 120)
            self.assertEqual(row["hits_0"], [])
            self.assertEqual(row["hits_1"], [1860*n + 3910 + 17*i for i in range(3)])

    def test_repeated_returns(self):
        for b, row in enumerate(run([("1", 0), ("hold", 1)], 2)):
            self.assertEqual(row["checkpoints"],
                             [(20, b), (197, 1-b), (446, 1-b), (623, b), (872, b)])

    def test_nand(self):
        self.assertEqual(run([("1", 0)], raw=15)[0]["alarm"], [6607, 6624, 6641, 6658])
        self.assertEqual(run([("1", 0)], raw=14)[0]["alarm"], [])

    def test_rotating(self):
        check()
