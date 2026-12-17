import unittest
from collections import Counter

from research.general.orbits.orbits import sample
from research.quick_stop.overview.quick_stop import SEED
from research.quick_stop.free.quick_stop_free import LATE, install, verify
from research.quick_stop.free_map.quick_stop_free_map import (
    COLD, SLOW, fill, forced, kind, launch, monitor, pair, replay, validate,
)


class PortProfiles(unittest.TestCase):
    def test_census(self):
        self.assertEqual(Counter(kind(i) for i in range(1024)),
                         {"32": 288, "43": 174, "quiet": 1, "switch": 561})
        self.assertEqual(len(forced()), 62)
        self.assertEqual(kind(682), "quiet")

    def test_tables(self):
        self.assertEqual(validate(), (202, 689, 1164, 1522))

    def test_all_edges(self):
        for i in range(1024):
            if kind(i) != "switch":
                continue
            p, q, k, n, tag, j = pair(i)
            self.assertTrue(0 <= p < 16384 and 0 <= q < 16384)
            self.assertEqual(fill(i, p) ^ fill(i, q), 1 << (j+30))
            self.assertEqual(launch(fill(i, p)), (k, 2, None))
            self.assertEqual(launch(fill(i, q)), (n, 0, tag))
            self.assertLessEqual(11*k+32, 109)
            self.assertLessEqual(n, 9)

    def test_thirty(self):
        self.assertEqual(fill(COLD, 0), 0x2AAA5A8E)
        for y in (0, 1, 38, 0xFFFF, 2**101-1):
            self.assertEqual(replay(COLD, y, "python"), "permanent waiting")
        self.assertEqual(fill(COLD, 30) ^ fill(170, 30), 1 << 29)
        self.assertEqual(replay(170, 30, "python"), 109)

    def test_deadline(self):
        self.assertEqual(pair(SLOW)[:2], (38, 34))
        self.assertEqual(replay(SLOW, 38, "python"), 109)
        self.assertEqual(replay(SLOW, 34, "python"), "permanent waiting")
        for i in (16, 271, 1006):
            self.assertEqual(replay(i, 0), 43)
            self.assertEqual(replay(i, 0xFFFF), 43)
        self.assertEqual(replay(3, 0), 32)
        self.assertEqual(replay(8, 0), 43)

    def test_later(self):
        for z, date in ((LATE, 1385), (SEED, None)):
            engine, rows = sample(install(z), [(t, 0, 36) for t in range(11*140)], "python")
            self.assertEqual(verify(engine, rows).stop, date)
            fixed, small = monitor(rows)
            self.assertEqual(small, date)
            if date is None:
                self.assertIsNone(fixed)
            else:
                self.assertEqual(fixed, (122, date))

    def test_errors(self):
        for i in (-1, 1024):
            with self.assertRaises(ValueError):
                kind(i)
        with self.assertRaises(ValueError):
            replay(SLOW, -1)
        with self.assertRaises(ValueError):
            pair(COLD)
