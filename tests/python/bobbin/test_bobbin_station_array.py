import unittest
from itertools import product

from research.bobbin.station_array.bobbin_station_array import (
    crossing, delayed, gates, read, slot, source,
)


class ArrayTests(unittest.TestCase):
    def test_complete_small_capacity(self):
        ordinary, changed = set(), set()
        for word in ("00", "01", "10", "11"):
            c = crossing("00", word)
            ordinary.add(c.cells)
            self.assertEqual(c.reports, tuple(read(i) for i, b in enumerate(word) if b == "1"))
            self.assertEqual(delayed(c, "00").edge, tuple(1-int(b) for b in word))
        silent = crossing("00", "00")
        for mask in ("00", "01", "10", "11"):
            c = delayed(silent, mask)
            changed.add(c.edge)
            if "1" in mask:
                self.assertEqual(c.reports[0], read(mask.index("1")))
            else:
                self.assertFalse(c.reports)
        all_pairs = set(product((0, 1), repeat=2))
        self.assertEqual(ordinary, all_pairs)
        self.assertEqual(changed, all_pairs)

    def test_distant_copy(self):
        c = crossing("00", "0000")
        self.assertEqual([slot(4, i) for i in range(4)], [5168, 3808, 2448, 1088])
        self.assertEqual(c.cells, (1, 0, 1, 0))
        d = delayed(c, "0101")
        self.assertEqual(d.edge, (1, 0, 1, 1))
        self.assertEqual(d.reports[0], 8976)

    def test_sources(self):
        for pair in ("00", "01", "10", "11"):
            c = crossing(pair, "")
            self.assertEqual(c.reports, (6256,) if pair == "11" else ())
            self.assertEqual(source(c), 76194234987345 if pair == "11" else None)
        for n in range(4):
            for values in product((0, 1), repeat=n+2):
                results = list(values)
                for i, j in gates(n):
                    results.append(1-results[i]*results[j])
                self.assertEqual(results[-1], (values[0] and values[1]) or any(values[2:]))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            crossing("1", "01")
        with self.assertRaises(ValueError):
            crossing("00", "002")
        with self.assertRaises(ValueError):
            delayed(crossing("00", ""), "1")


if __name__ == "__main__":
    unittest.main()
