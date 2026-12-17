import unittest
from itertools import product

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.penta_toll_swift.reach.penta_toll_swift_reach import board
from research.penta_toll_swift.scan.penta_toll_swift_scan import (
    direct, duration, first, radius, restored, seven, watch,
)
from research.penta_toll_swift.stream.penta_toll_swift_stream import seed


class ScanTests(unittest.TestCase):
    def test_all_blocks(self):
        for m in range(3):
            req = [(u, u % 2, 1) for u in range(2*m+2)]
            for word in product("01", repeat=4*m+3):
                row = Row("".join(word), -2*m)
                raw = sample(row, req, "python")[1]
                self.assertEqual("1" in raw, "1" in word)

    def test_path(self):
        for e in range(3, 20):
            t = 1 << e
            j = t-2*radius(e)
            self.assertEqual([watch(t+u) for u in range(duration(e))],
                             [j, j+1]*(radius(e)+1))
            self.assertEqual(watch(t+duration(e)), t+duration(e)+4)
        self.assertEqual(direct(seed(""), 65540), ())

    def test_all_words(self):
        for values in product("01", repeat=7):
            word = "".join(values)
            data = direct(seed(word), 2053)
            packed = []
            for e in range(3, 12):
                raw = restored(word, e)
                self.assertEqual("1" in raw, "1" in word[:4*radius(e)+1])
                packed.extend((1 << e)+i for i, b in enumerate(raw) if b == "1")
            self.assertEqual(data, tuple(packed))
            if "1" in word:
                k = word.index("1")
                when = first(k)
                self.assertIn(data[0], (when, when+1))
                self.assertEqual(sum(t in data for t in (when, when+1)), 2-k % 2)

    def test_earliest_source(self):
        for k in range(9):
            t = first(k)
            row = seed("0"*k+"1011")
            for s in (0, 1, t//2, t-1):
                after = direct(row, t+1, flip=(s, s-k))
                self.assertTrue(not after or after == (t, t+1))
                if k % 2 == 0:
                    self.assertEqual(after, ())
        for k in range(65):
            e = 4*((k+3)//4)+3
            raw = restored("0"*k+"1", e)
            p = first(k)-(1 << e)
            self.assertEqual(raw[:p], "0"*p)
            self.assertEqual(raw[p:p+2].count("1"), 2-k % 2)

    def test_reference_cone(self):
        tests = [(seed("00001"), 0, None), (seed("00001"), 0, (70, 66)),
                 (board(1, 1), 3, None), (board(0, 1), 3, None), (board(1, 1), 3, (1, -1))]
        for row, shift, flip in tests:
            req = [(t, watch(t+shift)-shift, 1) for t in range(260)]
            values = sample(row, req, "python", flip=flip)[1]
            self.assertEqual(tuple(i for i, v in enumerate(values) if v == "1"),
                             direct(row, 259, shift=shift, flip=flip))
        a, b, changed = seven(2050)
        self.assertEqual(a, ())
        self.assertEqual(b[:2], (5, 6))
        self.assertEqual(changed[:2], (125, 126))

    def test_invalid(self):
        for action in (lambda: watch(-1), lambda: first(-1), lambda: restored("", 2),
                       lambda: direct(Row("1"), 5), lambda: direct(seed(""), 3, flip=(0, 4))):
            with self.assertRaises(ValueError):
                action()


if __name__ == "__main__":
    unittest.main()
