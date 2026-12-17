from itertools import product
from unittest import TestCase

from research.general.rule30.rule30 import compile_trace
from research.two.column.two_column import IDLE, Trial, prescribe, replay, wire


class StationTest(TestCase):
    def test_every_word(self):
        for n in range(8):
            for t in product("01", repeat=n):
                v = "".join(t)
                row = prescribe(v)
                self.assertEqual(row.start, -4*n)
                self.assertEqual(row.left, "01")
                # Independent scalar inverse for all 4n+1 installed bits.
                self.assertEqual(row.data, compile_trace(v+"1"*(3*n+1)).data)

    def test_all_adjacent_cases(self):
        cases = tuple(Trial(True, *u) for u in product((False, True), repeat=4))+(IDLE,)
        trials = tuple(t for pair in product(cases, repeat=2) for t in pair)
        r = replay(trials)
        self.assertEqual(r.column, wire(trials)+"1"*21)
        self.assertEqual(r.hits, tuple(13*k+1 for k, t in enumerate(trials) if all(t)))

    def test_isolated(self):
        yes = Trial(True, True, True, True, True)
        for j in range(5):
            failed = Trial(*(i != j for i in range(5)))
            t = (IDLE,)*5+(failed, yes, IDLE, failed)
            self.assertEqual(replay(t, backend="python").hits, (79,))

    def test_initial_segment(self):
        for a, b in product(("101", "00111", "1100"), repeat=2):
            self.assertEqual(prescribe(a+b).data[-len(a):], prescribe(a).data[-len(a):])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            prescribe("1a")
        with self.assertRaises(ValueError):
            replay((), extra=-1)
