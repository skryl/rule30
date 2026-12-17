from itertools import product
import unittest

from research.general.coupled_read import recurrent_couple as rc


class CoupleTests(unittest.TestCase):
    def test_loaded_array(self):
        triples = [f"{n:03b}" for n in range(8)]
        row = rc.seed("10", triples)
        echo = list(rc.parallel(row, len(triples)))
        self.assertEqual([p for p, _ in echo], triples)
        for p, value in echo:
            x, y, z = map(int, p)
            self.assertEqual(value, z ^ ((1-x) & y))
        other = rc.seed("01", [f"{7-n:03b}" for n in range(8)])
        changed = [i for i in range(-600, 2000) if row[i] != other[i]]
        self.assertEqual(changed, [69, 70] + [512+128*i+j
                         for i in range(8) for j in (16, 69, 70)])

    def test_chain(self):
        triples = [f"{n:03b}" for n in range(8)]
        for p in ("00", "01", "10", "11"):
            row = rc.seed(p, triples)
            for flip in [None] + list(product(range(3), rc.EDITS)):
                x, y = map(int, p)
                for r in rc.replay(row, 6, flip):
                    i = r.index
                    x ^= flip == (i, "x")
                    y ^= flip == (i, "y")
                    self.assertEqual(r.first, f"{x}{y}")
                    self.assertEqual(r.arms, f"1{int(not (x or y))}{1-x}{y}")
                    x ^= flip == (i, "copy-x")
                    y ^= flip == (i, "copy-y")
                    self.assertEqual(r.copy, f"{x}{y}")
                    g = ((1-x) & y) ^ (flip == (i, "gate"))
                    self.assertEqual((r.gate, r.report), (g, 1-g))
                    x, y = g, 1-g

    def test_long(self):
        row = rc.seed("01", ("100", "011"))
        for i, r in enumerate(rc.replay(row, 40)):
            self.assertEqual(r.gate, 1-(i % 2))

    def test_errors(self):
        with self.assertRaises(ValueError):
            rc.seed("1")
        with self.assertRaises(ValueError):
            rc.seed("00", ("10",))


if __name__ == "__main__":
    unittest.main()
