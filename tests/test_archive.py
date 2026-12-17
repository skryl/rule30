import unittest

from research.general.archive.archive import example, short_periods
from research.general.counter.fanout import ROOT
from research.general.orbits.orbits import EXE
from research.general.archive.raw_counter import force, truth


@unittest.skipUnless((ROOT / "clock_fast").is_file(), "build clock_fast for these replays")
class TestArchive(unittest.TestCase):
    def test_copies(self):
        short_periods()
        for word in "01":
            t, entries = example(word)
            self.assertEqual(t, 68)
            self.assertEqual([j for j, _ in entries], [68, 60, -68])
            self.assertEqual([v[-1] for _, v in entries], [word]*3)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for this replay")
    def test_change(self):
        for old in "01":
            for new in "01":
                t, entries = example(old, new)
                self.assertEqual(t, 65540)
                self.assertEqual([v[-1] for _, v in entries], [old, new, new])

    def test_control(self):
        for i in range(4):
            rows = list(truth(i))
            self.assertEqual(len(rows), 2 << i)
            first = rows[:1 << i]
            self.assertEqual(len({r[1] for r in first}), 1 << i)
            self.assertEqual(sum(r[2] for r in first) % 2, 1)

    def test_reaches(self):
        for n in range(4):
            for d in (0, 1, 8, 23, 127):
                rows = list(force(n, d, 300))
                for i in range(len(rows)-d):
                    self.assertTrue(any(a != b for _, _, a, b in rows[i:i+d+1]))
