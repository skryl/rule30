import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.tag_relay_apex.tag.tag_relay_apex_tag import PERIOD, WORDS
from research.tag_relay_apex.tag_row.tag_relay_apex_tag_row import COLUMN, OFFSET, PATTERN, START, column, replay


class ApexTagRow(unittest.TestCase):
    def test_literal_and_continuations(self):
        self.assertEqual((START, len(PATTERN), OFFSET), (-894, 15, 2107))
        self.assertEqual(int(COLUMN[::-1], 2), 0x539)
        low = int(PATTERN[::-1], 2)
        self.assertEqual(low, 0x466f)
        for u in range(64):
            self.assertEqual(column(low | (u << 15)), COLUMN)
            self.assertEqual(column((low ^ 1) | (u << 15)), COLUMN[:-1]+"0")
        self.assertEqual(low & ((1 << 14)-1), 0x866f & ((1 << 14)-1))
        self.assertEqual(column(0x866f), "10011100001")

    def test_validation(self):
        with self.assertRaises(ValueError):
            replay(5, 0)
        with self.assertRaises(ValueError):
            replay(len(WORDS), 1)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_first_hits_and_silence(self):
        initial = {"": 0, "1": 1, "0": 1, "01": 2, "11": 2, "01011": 5, "11011": 5}
        for i, w in enumerate(WORDS):
            _, ticks, hits = replay(i, 6, left="1011", right="010001")
            self.assertEqual(ticks, 104280)
            self.assertEqual(hits, tuple(k*PERIOD + OFFSET for k in range(initial.get(w, 6), 6)))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_dates(self):
        self.assertEqual(replay(WORDS.index("01"), 4)[2], (36867, 54247))
        self.assertEqual(replay(WORDS.index("011"), 4, right="1")[2], ())


if __name__ == "__main__":
    unittest.main()
