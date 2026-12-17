import unittest

from research.penta.post_rhythm.penta_post_rhythm import copy, examples, insert, interval
from research.general.rule30.rule30 import Row, words


class PostRhythm(unittest.TestCase):
    def test_insert(self):
        bg = Row("1100100", -3, "001", "01011")
        for i in (-11, 0, 16):
            for d in (0, 1, 7):
                x = insert(bg, i, d, "01101")
                for j in range(-40, 40):
                    b = int("01101"[j-(i-d-4)]) if i-d-4 <= j <= i-d else bg[j]
                    self.assertEqual(x[j], b)

    def test_break(self):
        for _, bg, i, p, d in examples():
            before = interval(bg, i, 1, 0, d)
            other = interval(insert(bg, i, d, "11"), i, 1, 0, d)
            self.assertEqual(before[p:], before[:-p])
            self.assertEqual(before[:-1], other[:-1])
            self.assertNotEqual(other[-1], other[-1-p])

    def test_copy(self):
        for _, bg, i, _, d in examples():
            w, raw = copy(bg, i, d, "00000010", 2)
            self.assertEqual(w[0], "1")
            self.assertEqual(raw, ("0000", "0001", "0011"))
        for base in words(5):
            if len(base) >= 3:
                w, raw = copy(Row("", -1, "001", "01011"), 0, 6, base, 1)
                self.assertEqual(w[0], "1")
                self.assertEqual(raw[0], base[1:-1])


if __name__ == "__main__":
    unittest.main()
