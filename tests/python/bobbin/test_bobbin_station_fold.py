import unittest
from itertools import product

from research.bobbin.station_fold.bobbin_station_fold import (
    bits, crossing, delayed, read, slot, source,
)


class FoldTests(unittest.TestCase):
    def test_selected_highs(self):
        for pair in ("00", "01", "10", "11"):
            c = crossing(pair, "")
            self.assertEqual(c.reports, (6256,) if pair == "11" else ())
            self.assertEqual(source(c), 76194234987345 if pair == "11" else None)
        c = crossing("10", "101")
        self.assertEqual(c.samples, bits("10101" "1" "010" "110" "010" "1"))
        self.assertEqual(c.reports, (7616, 8432, 9792, 11152))
        replay = delayed(c, "000")
        self.assertEqual(replay.data, bits("101"))
        self.assertEqual(replay.reports, c.reports)

    def test_complete_small_capacity(self):
        words = ("00", "01", "10", "11")
        expected = set(product((0, 1), repeat=2))
        ordinary = {crossing("00", word).cells for word in words}
        self.assertEqual(ordinary, expected)
        silent = crossing("00", "00")
        changed = set()
        for mask in words:
            result = delayed(silent, mask)
            changed.add(result.data)
            if "1" in mask:
                self.assertEqual(result.reports[0], read(mask.index("1")))
            else:
                self.assertFalse(result.reports)
        self.assertEqual(changed, expected)

    def test_exact_first_and_saturation(self):
        c = crossing("00", "0000")
        self.assertEqual([slot(4, i) for i in range(4)], [5168, 3808, 2448, 1088])
        self.assertEqual(c.cells, (1, 0, 0, 1))
        d = delayed(c, "0101")
        self.assertEqual(d.edge, (1, 0, 0, 1))
        self.assertEqual(d.data, (0, 1, 1, 1))
        self.assertEqual(d.reports[0], 8976)
        c = crossing("11", "0")
        self.assertEqual(c.reports, (6256, 8432))
        d = delayed(c, "1")
        self.assertEqual(d.reports[0], 6256)
        self.assertNotIn(7616, d.reports)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            crossing("1", "01")
        with self.assertRaises(ValueError):
            crossing("00", "002")
        with self.assertRaises(ValueError):
            delayed(crossing("00", ""), "1")


if __name__ == "__main__":
    unittest.main()
