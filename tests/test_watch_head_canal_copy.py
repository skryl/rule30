from unittest import TestCase, skipUnless

from research.general.orbits.orbits import EXE
from research.watch_head_canal.copy.watch_head_canal_copy import INPUTS, PROGRAM, replay


class Copy(TestCase):
    def test_generator(self):
        for word in INPUTS:
            rows = list(PROGRAM.states(word, 3))
            self.assertFalse(any(p == 1 and w.startswith("1") for p, w in rows[:-1]))
            self.assertEqual(rows[-1], (1, "1"*word.count("1")))

    def test_negative(self):
        for edit in (None, "read"):
            self.assertIsNone(replay(428, "000", edit, "python")[1].first)
        with self.assertRaises(ValueError):
            replay(428, "000", "write")

    @skipUnless(EXE.is_file(), "native long replay")
    def test_late_immunity(self):
        for word, start, read, x, y, first in (
                ("001", 6326, 6326, 0, 0, 55795),
                ("100", 6146, 6578, 1, 0, 55509),
                ("101", 6146, 55474, 0, 1, 55509)):
            actual = replay(428, word)[1]
            self.assertEqual((actual.write[0], actual.write[2]), (start, x))
            self.assertEqual((actual.read[0], actual.read[2]), (read, y))
            self.assertEqual(actual.first, first)
            for t in {start, (start+read)//2, read}:
                changed = replay(428, word, t)[1]
                self.assertEqual(changed.read[2], 1-y)
                self.assertEqual(changed.first, first)

    def test_bounds(self):
        with self.assertRaises(ValueError):
            replay(427, "101")
        with self.assertRaises(ValueError):
            replay(428, "101", 6145)
        with self.assertRaises(ValueError):
            replay(428, "101", 55475)
