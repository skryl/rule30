"""Direct checks of the expansion and the unbounded silent queue."""
import unittest

from research.compass_bell.crest_growth import compass_bell_crest_growth as g
from research.general.rule30.rule30 import words


class GrowthTest(unittest.TestCase):
    def test_expansion(self):
        for q in range(4):
            for w in words(7):
                v = g.expand(q, w)
                self.assertEqual(len(v), len(w)+3*(len(w)//3)*q)
                recovered = "".join(v[j:j+3] for j in range(0, len(v), 3*(q+1)))
                self.assertEqual(recovered, w)
                for j in range(3*len(w)+8):
                    gap = g.time(q, w, j+1)-g.time(q, w, j)
                    self.assertIn(gap, (11, 264, 264+286*q))

    def test_infinite_branch(self):
        for q in (1, 2, 5, 13):
            for m in (1, 3):
                for j, (phase, rem) in enumerate(g.table(q).states("101"*m, 300)):
                    if j % 3 == 0:
                        self.assertEqual((phase, rem), (0, "101"*(m+q*(j//3))))
                    elif phase == 1:
                        self.assertEqual(rem[0], "0")

    def test_mark_times(self):
        q, n = 2, 3
        silent = g.replay(q, "101"*n, "python")
        self.assertEqual((silent.command, silent.sign, silent.alarm), (None, None, None))
        self.assertGreater(silent.max_tape, 100)
        for i in range(n):
            w = "101"*i+"001"+"101"*(n-i-1)
            r = g.replay(q, w, "python")
            self.assertEqual(r.command, 3*(n+i*(q+1))+1)
            self.assertGreaterEqual(r.command, len(w))
            self.assertEqual(r.sign, 11+286*((n+i)*(q+1)))
            self.assertEqual(r.alarm, r.sign+29)

    def test_irregular_inputs(self):
        for q in (0, 1, 2):
            self.assertEqual(g.verify(3, q, "python")[0], 15)

    def test_invalid(self):
        for q in (-1, 1.5):
            with self.assertRaises(ValueError):
                g.table(q)
        with self.assertRaises(ValueError):
            g.expand(1, "x")


if __name__ == "__main__":
    unittest.main()
