from itertools import product
from unittest import TestCase

from research.double_relay_bobbin_track.pulse_gap.double_relay_bobbin_track_pulse_gap import (
    Visit, board, experiment, installed, probe, replay, stamp, visits, wall,
)


class SparseTests(TestCase):
    def test_pair(self):
        for a, b in product((0, 1), repeat=2):
            expected = Visit(0, a | b, 8 if a == b else 0)
            self.assertEqual(replay(3, a, b)[0], expected)
            for c in (0, 1):
                v = replay(3, a, b, replacements={0: c})[0]
                self.assertEqual(v, Visit(0, c, 8 if not c or a & b else 0))

    def test_idle_lock(self):
        for pairs in (False, True):
            for a, b in product((0, 1), repeat=2):
                results = replay(10, a, b, pairs=pairs, right="100101")
                self.assertEqual([v.start for v in results], [stamp(i) for i in range(10)])
                self.assertEqual({v.data for v in results[2:]}, {0})
                if not pairs:
                    self.assertTrue(all(v.start == v.last for v in results))

    def test_literal_orbit_and_horizon(self):
        for carrier in (False, True):
            self.assertEqual(wall(240, carrier=carrier)[:102], wall(101, carrier=carrier))
        for a in (0, 1):
            row = installed(200, a, right="10101")
            other = installed(200, 1-a, right="10101")
            self.assertEqual([i for i in range(-210, 170) if row[i] != other[i]], [5])
            col, windows, _ = experiment(row, 200, carrier=True)
            actual = list(row.cone(0, 7, 200))
            self.assertEqual([sum(v << j for j, v in enumerate(w)) for w in actual], windows)
            self.assertEqual(col, "".join(str(w[2]) for w in actual))
            self.assertEqual(visits(col, carrier=True)[:3], replay(3, a, carrier=True))
            self.assertEqual([v.data for v in visits(col, carrier=True)[:3]], [a, a, 1-a])

    def test_fresh_gates(self):
        for a, b, c in product((0, 1), repeat=3):
            for right in ("0", "10111", "1"):
                col, _, gates = experiment(installed(121, a, right=right), 121,
                                           {0: b, 1: c}, carrier=True)
                self.assertEqual(gates, [(20, a, b), (57, b, c), (113, 1-c, 1-c)])
                self.assertEqual(visits(col, carrier=True), [
                    Visit(18, b, 18 if a and b else 26),
                    Visit(55, c, 55 if c and a == b else 63),
                    Visit(111, 1-c, 119 if c else 111),
                ])

    def test_unbounded_schedule(self):
        q = replay(24, 1, carrier=True, replacements={14: 1, 20: 0})
        self.assertEqual([v.start for v in q], [probe(i) for i in range(24)])
        self.assertEqual((q[14].data, q[20].data), (1, 0))
        for i, (v, w) in enumerate(zip(q, q[1:])):
            self.assertLessEqual(19*i + 29, w.last - v.last)
            self.assertLessEqual(w.last - v.last, 19*i + 45)
        self.assertEqual({v.data for v in q[4:]}, {0, 1})

    def test_validation(self):
        with self.assertRaises(ValueError):
            board(-1)
        with self.assertRaises(ValueError):
            replay(1, replacements={3: 1})
        with self.assertRaises(ValueError):
            replay(4, carrier=True, pairs=False)
