import unittest

from research.march.choice.march_choice import queries, replay
from research.penta.counter.penta_counter import TRANSFER, Symbol
from research.penta.triad.penta_triad import Token, visit


class ChoiceTests(unittest.TestCase):
    def test_select_and_restore(self):
        for q in (0, 1):
            script = [(1, 0, 0), (0, 1, 0)]
            for w in (False, True):
                self.assertEqual(replay(script, q, wired=w)[1:], ([1-q, q], 1-q))

    def test_visit(self):
        a = Token("base", Symbol("current", 0, False, "L"))
        for q in (0, 1):
            carry, out, alarm = visit(TRANSFER, q, a)
            script = list(queries(TRANSFER, [a], [(0, None)]))
            self.assertEqual(replay(script, q)[1:], ([out[0] is None, alarm], carry))

    def test_local_halt_and_blank(self):
        h = Token("base", Symbol("current", 2, False, "L"))
        script = list(queries(TRANSFER, [None, h], []))
        self.assertEqual(replay(script, 0)[1:], ([0, 1], 0))
        with self.assertRaises(ValueError):
            replay([], 0)
