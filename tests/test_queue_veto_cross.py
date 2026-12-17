"""Finite projection checks on a short unit-stride moving header.

These are direct Rule 30 samples. The singleton uses the same Binary
age arithmetic but has no comparator circuit, Bobbin program or alarm.
"""
from itertools import product
import unittest

from research.copper.twice.copper_twice import age
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, words


class DelayedTests(unittest.TestCase):
    def test_projection_and_empty_boundary(self):
        row = Row("1")
        rank = 2
        positive = "100001"  # Same six leading bits as the Clash marker
        negative = "0"
        times = (0, 2, 5, 13, 67, 103)
        limit = rank + 6
        width = 2 * (1 << limit) + 1
        _, traces = sample(row, [(1 << i, (1 << i) + 1 - width, width)
                                 for i in range(limit + 1)])
        taps = [x[:-1].rfind("1") + 1 - width for x in traces]
        self.assertTrue(all(a > b for a, b in zip([0]+taps, taps)))
        self.assertGreaterEqual(taps[-1], 1-width)
        start, pin = taps[-1], taps[rank+1]

        candidates = [*product(range(5), words(4)), (rank, positive)]
        points = sorted((age(j, tape)+delay, j, tape, delay)
                        for j, tape in candidates for delay in times)
        _, traces = sample(row, [(t, t + start, 1-start) for t, *_ in points])
        at = {key[1:]: value for key, value in zip(points, traces)}

        for value in (positive, negative):
            date = age(rank, value)
            cut = (date + 1, date + 1 + pin)
            _, edits = sample(row, [(date+d, date+d+start, 1-start) for d in times],
                              flip=cut)
            for d, edited in zip(times, edits):
                actual = at[rank, value, d]
                if value == positive:
                    empty = at[rank, "", d]
                    self.assertEqual(actual[1:], empty[1:])
                    self.assertNotEqual(actual[0], empty[0])
                for j, tape in candidates:
                    head = tape[:1] or "1"
                    candidate = at[j, tape, d][pin-start:]
                    self.assertEqual(candidate == actual[pin-start:],
                                     j == rank and head == value[0])
                    if d > 1:
                        self.assertEqual(candidate == edited[pin-start:],
                                         j == rank and head != value[0])
