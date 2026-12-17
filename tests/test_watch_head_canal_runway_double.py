from itertools import product
import unittest

from research.watch_head_canal.runway.watch_head_canal_runway_double import replay


class DoubleTests(unittest.TestCase):
    def test_two_marked_commands(self):
        outcomes = [replay("11", a, b) for a, b in product((0, 1), repeat=2)]
        self.assertEqual(outcomes, [
            ((0, 1), 2, 332, 4312410), ((0, 1), 3, 775, None),
            ((0, 0), 1, 231, None), ((0, 0), 1, 138, 4312345),
        ])

    def test_parent_and_child(self):
        outcomes = [replay("10", a, b, n=3) for a, b in product((0, 1), repeat=2)]
        self.assertEqual(outcomes, [
            ((0, 0), 1, 385, 4312592+387), ((0, 0), 1, 205, None),
            ((0, 1), 1, 231, None), ((0, 1), 2, 267, 4312345+387),
        ])
