import unittest

from research.compass.perch.compass_perch import (ACROSS, COLUMN, WIDTH, Record, bit, branch,
                           first_change, install, period, replay, wait)
from research.general.rule30.rule30 import Row


class PerchTest(unittest.TestCase):
    def test_phases(self):
        self.assertEqual(sorted(map(wait, range(WIDTH))), list(range(0, 310, 2)))
        for d in range(WIDTH):
            self.assertEqual(branch(d, True), (COLUMN, ACROSS))
            temporal, spatial = branch(d, False)
            self.assertNotEqual(temporal, COLUMN)
            self.assertNotEqual(spatial, ACROSS)

    def test_background(self):
        # Unpacked three-neighbor oracle, checking both tick parities.
        for d in range(WIDTH):
            wall = Row("", 0, period(d+1), period(d+1)[::-1])
            rows = ["".join(map(str, line)) for line in wall.cone(0, 5, 6)]
            self.assertEqual(int(rows[2][2]), bit(d+29))
            for t in (0, 1):
                self.assertNotEqual(rows[t], ACROSS)
                self.assertNotEqual("".join(s[0] for s in rows[t:t+6]), COLUMN)

    def test_installs(self):
        a, b = [install(v) for v in (0, 1)]
        self.assertEqual((a[0], b[0]), (20480, 28672))
        for _, row in (a, b):
            self.assertEqual((row.left, row.right), (period(0), "0"))
        with self.assertRaises(ValueError):
            install(2)

    def test_raw_and_late(self):
        self.assertEqual(first_change(), -28)
        _, examples = replay()
        self.assertEqual(examples, [
            Record(1, 0, 12288, 12265, COLUMN, ACROSS),
            Record(0, 0, 12288, 12265, "100101", "101111"),
            Record(0, 128, 20480, 20457, COLUMN, ACROSS),
        ])
