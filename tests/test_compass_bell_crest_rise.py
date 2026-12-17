"""Check growing signed cyclic tag passes and their stationary Rule 30 gate."""
import unittest

from research.compass_bell.crest_rise import compass_bell_crest_rise as a
from research.general.rule30.rule30 import words


class RiseTest(unittest.TestCase):
    def test_population(self):
        for w in words(9):
            pairs = a.tests(w)
            d = next((i for i, (x, y) in enumerate(pairs) if x != y), None)
            self.assertEqual(d is None, w.count("1") == w.count("0"))
            self.assertEqual(a.source(a.P, a.MARK, a.seed(w), len(pairs))[1], d)
            u = w
            for i in range(len(pairs)):
                self.assertEqual((len(u) % 2 == 1), d == i)
                if i == d:
                    break
                v = a.walk(u)
                self.assertTrue(2*len(u) <= len(v) <= 3*len(u))
                self.assertEqual(2*(v.count("1")-v.count("0")),
                                 5*(u.count("1")-u.count("0")))
                u = v

    def test_projection(self):
        for w in words(5):
            tape = a.seed(w)
            _, first = a.source(a.P, a.MARK, tape, len(a.tests(w)))
            for d in range(3):
                if first is not None and first < d:
                    break
                self.assertEqual(a.project(tape, d), a.padded.frame(a.P, tape, d))
        with self.assertRaises(ValueError):
            a.slot("", -1, 0)

    def test_late(self):
        times = []
        for n in (5, 6, 8, 4):
            w = "1"*n+"0"*(8-n)
            result = a.replay(w, 2, "python")
            times.append(result.first)
            self.assertEqual(result.patch, 25805)
            if n == 6:
                self.assertEqual((result.command, result.lengths), (245, (30, 66, 153)))
            if n == 4:
                self.assertEqual(result.lengths, (30, 66, 156))
        self.assertEqual(times, [701, 1101, 1501, None])

    def test_diagnostic(self):
        self.assertEqual(a.diagnostic("11111111", "python"), (1500, 1, 1501, None))
        self.assertEqual(a.diagnostic("11110000", "python"), (1500, 0, None, 1501))
        with self.assertRaises(ValueError):
            a.diagnostic("11111100", "python")


if __name__ == "__main__":
    unittest.main()
