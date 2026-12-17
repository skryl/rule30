from itertools import product
import unittest

from research.general.rule30.rule30 import Row
from research.track.heartbeat.track_heartbeat import horizon, witness


class EdgeTests(unittest.TestCase):
    def test_two_starts(self):
        row = Row("11", -1)
        seen = set()
        for a, gap, site, p, q in product(range(3), (1, 2, 3), (-5, 0, 2), (1, 3), (1, 2)):
            b = a+gap
            warm = (3, 1)
            _, age, t, u = witness(row, a, b, site, p, q, warm)
            self.assertIn(age, (a, b))
            seen.add(age == a)
            self.assertEqual(u-t, p if age == a else q)
            self.assertGreaterEqual(t, warm[age == b])
            start = max(a+warm[0], b+warm[1])
            end = horizon(site+a, site+b, -1, p, q, start)
            self.assertGreaterEqual(t+age, start)
            self.assertLessEqual(u+age, end)
            trace = list(row.cone(site+age, site+age, u+age))
            self.assertNotEqual(trace[t+age], trace[u+age])
        self.assertEqual(seen, {True, False})

    def test_edge_inside_patch(self):
        row = Row("00101", 1, right="011")
        args = row, 0, 1, -9, 1, 1
        self.assertEqual(horizon(-9, -8, 3, 1, 1, 1), 12)
        expected = (1, 9, 10)
        self.assertEqual(witness(*args)[1:], expected)
        self.assertEqual(witness(*args, backend="python")[1:], expected)

    def test_hypotheses(self):
        for x in (Row("1", left="10"), Row("0")):
            with self.assertRaises(ValueError):
                witness(x, 0, 1, 0, 1, 1)
        with self.assertRaises(ValueError):
            horizon(0, 1, 0, -3, -3)
        with self.assertRaises(ValueError):
            witness(Row("1"), 1, 1, 2, 1, 1)
