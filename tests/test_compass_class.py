from itertools import product
from unittest import TestCase

from research.compass.study_class.compass_class import Program, recipe, witnesses
from research.compass.trim.compass_trim import first


def table(mark, a, da, db, k, r):
    rules = [""]*3
    rules[(a+mark-2) % 3] = "0"*da
    length = 3*k+db
    rules[(1-a+mark-2) % 3] = "".join("1" if i % 3 == r and i < 3*k else "0" for i in range(length))
    return Program(tuple(rules))


class TestCompassClass(TestCase):
    def test_residues(self):
        params = product(range(3), range(2), range(3), range(3), range(6), range(3))
        for mark, a, da, db, k, r in params:
            p = table(mark, a, da, db, k, r)
            predicted = bool(da and k % 3 and (k == 1 or db == 0))
            self.assertEqual(recipe(p, mark) is not None, predicted)
            if predicted:
                u, v, w = witnesses(p, mark, 1, 2)
                self.assertEqual(first(p, mark, u+w), 2)
                self.assertIsNone(first(p, mark, v+w))

    def test_separation(self):
        for k in (1, 2, 4, 5):
            p = table(1, 1, 2, 0, k, 2)
            for m in range(1, 5):
                for n in range(m):
                    u, v, w = witnesses(p, 1, n, m)
                    self.assertEqual(first(p, 1, u+w), n+1)
                    self.assertIsNone(first(p, 1, v+w))

    def test_regular(self):
        for rules in (("10", "01", ""), ("0", "110", ""), ("0", "100100100", "")):
            self.assertIsNone(recipe(Program(rules), 2))
            with self.assertRaises(ValueError):
                witnesses(Program(rules), 2, 0, 1)
