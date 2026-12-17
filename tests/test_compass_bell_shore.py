from itertools import product
from unittest import TestCase

from research.compass_bell.overview.compass_bell import Target
from research.compass_bell.shore.compass_bell_shore import (CARRIER, FOUR, WALL, Entry, cell, changes, first,
                                flight, full, records, reduced)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import words


class TestBellShore(TestCase):
    def test_wall(self):
        self.assertEqual(len(CARRIER), 260)
        _, orbit = sample(WALL, [(t, -t, 260) for t in range(6)], "python")
        self.assertEqual(orbit[0], orbit[-1])
        self.assertEqual([j for j in range(260) if all(v[j] == "0" for v in orbit)],
                         [j for j in range(260) if j % 52 in (0, 19)])
        _, station = sample(WALL, [(t, 2, 1) for t in range(104)])
        self.assertIsNone(first(station))

    def test_raw_head(self):
        for k, j, w in product(range(2), (0, 1, 4, 67), words(3)):
            p = Target(FOUR.program, k)
            a = Entry(p, 2**53+13, j, w)
            self.assertEqual(a.stamp % 13 == 0, a.hot)
            self.assertEqual(WALL[a.pin] != a.head, a.hot)
            self.assertEqual((a.pin-1) % 52 in (0, 19), a.hot)

    def test_two_payloads(self):
        for phase, tape, bit in product(range(2), ("", "0", "1"), (0, 1)):
            a = Entry(Target(FOUR.program, phase), 0, 0, tape)
            results = [flight(a, bit, suffix=suffix)[1:] for suffix in ("0", "10111001")]
            self.assertEqual(results[0], results[1])
            self.assertEqual(first(results[0][-1]), 7 if bit and a.hot else None)

    def test_exact_orbit(self):
        a = Entry(Target(FOUR.program, 0), 0, 0, "1")
        self.assertEqual(a.receipt, 54306)
        self.assertEqual(full(a)[1:], ("101", "0", "00010100"))
        self.assertEqual(reduced(a, 0)[1:], ("100", "1", "00010101"))
        b = Entry(FOUR, 0, 0, "1")
        self.assertEqual(full(b)[2], "0")

    def test_program(self):
        es = list(records(FOUR, "1", 8))
        self.assertEqual([a.stamp for a in es], [167, 94016])
        self.assertEqual(changes(es), {30085348: 1})
        self.assertEqual(cell(FOUR, "1", es[1].pin), 1)
        self.assertEqual(first(reduced(es[1], es[1].head)[-1]), 7)
        self.assertFalse(changes(records(FOUR, "", 8)))

    def test_bounded_queries(self):
        for k, data in product(range(4), words(3)):
            p = Target(FOUR.program, k)
            es = list(records(p, data, 4))
            edits = changes(es)
            self.assertLessEqual(len(edits), 1)
            for a in es:
                for i in (a.pin-1, a.pin, a.pin+1):
                    self.assertEqual(cell(p, data, i), edits.get(i, WALL[i]))
        for i in (-1, 0, 1, 100):
            self.assertEqual(cell(FOUR, "1", i), WALL[i])
