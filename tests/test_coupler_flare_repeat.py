import unittest

from research.coupler.flare_repeat.coupler_flare_repeat import FIRST, LOSS, SECOND, WORD, dates, replay


class FlareRepeatTests(unittest.TestCase):
    def test_two_generations(self):
        v = replay()
        self.assertEqual(v.starts, (2641, 16536))
        self.assertEqual((v.data, v.second), ("0", "1001"))
        self.assertLess(v.starts[0]+len(WORD), SECOND[0])

    def test_physical_drop(self):
        v = replay((LOSS,))
        self.assertEqual(v.starts, (16105,))
        self.assertEqual((v.data, v.second), ("1", "1001"))

    def test_first_tap(self):
        self.assertEqual(replay((FIRST,)).starts, ())

    def test_regenerated_tap(self):
        v = replay((SECOND,))
        self.assertEqual(v.starts, (2641,))
        self.assertEqual((v.data, v.second), ("0", "0001"))
        w = replay((LOSS, SECOND))
        self.assertEqual(w.starts, (16581,))
        self.assertEqual((w.data, w.second), ("1", "0001"))

    def test_column_word(self):
        self.assertEqual(dates(WORD[:-1]+WORD), (0, 12))
        self.assertEqual(dates("10"*500), ())


if __name__ == "__main__":
    unittest.main()
