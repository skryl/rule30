"""Linked physical marker outputs and one-cell counterfactuals."""
from itertools import product
import unittest

from research import REPO_ROOT
from research.track.spool import quotient as q


class Quotient(unittest.TestCase):
    def test_pivot(self):
        for bit, i in product((0, 1), range(8)):
            self.assertEqual(q.probe(bit, i), int(bit and i == 0))
        self.assertEqual(q.lean(),
                         (REPO_ROOT/"Rule30"/"TrackSpoolQuotientTapCheck.lean").read_text())

    def test_one_order(self):
        for d, m, n in product(range(1, 8), (1, 3, 15), range(9)):
            w = (0, 1)*n+(0,)
            yes, tape = q.single(w, d, m)
            self.assertEqual(len(tape), (m+1)*len(w))
            self.assertEqual(yes, n % d == 0)
            self.assertEqual(sum(tape), m*(n//d) if yes else n)
            self.assertTrue(all(not b or w[i//(m+1)] for i, b in enumerate(tape)))

    def test_passes(self):
        for n in range(8):
            for w in product((0, 1), repeat=n):
                r = q.linked(w)
                self.assertEqual(sum(r.first), sum(w) if sum(w) % 2 else sum(w)//2)
                self.assertEqual(len(r.first), n*4)
                self.assertEqual(len(r.second), n*4)
                self.assertEqual(r.alarm, bool(sum(r.first) % 2))
                carry = 0
                for a, b in zip(r.first, r.second):
                    self.assertEqual(b, a if r.alarm else a and carry)
                    carry ^= a

    def test_remove_generated(self):
        for w in ("1111", "1010011", "11100011111", "101"*12):
            normal = q.linked(w)
            self.assertFalse(normal.alarm)
            for i, lit in enumerate(normal.second):
                if not lit:
                    continue
                trial = q.linked(w, erase=i)
                self.assertEqual((i % 4, trial.first[i], trial.second[i]), (3, 0, 0))
                self.assertEqual(normal.first[:i], trial.first[:i])
                self.assertEqual(normal.second[:i], trial.second[:i])
                self.assertTrue(trial.alarm)
                self.assertEqual(trial.state, 2)
                for j in range(i+1, 4*len(w), 4):
                    def ones(tape):
                        return sum(tape[j:j+4])
                    self.assertEqual(ones(normal.first), ones(trial.first))
                    self.assertEqual(ones(normal.first), ones(normal.second)+ones(trial.second))


if __name__ == "__main__":
    unittest.main()
