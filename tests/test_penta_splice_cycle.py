from itertools import product
from unittest import TestCase

from research.general.orbits.orbits import EXE
from research.penta.splice.penta_splice import west
from research.penta.splice_cycle.penta_splice_cycle import columns, replay


class ColumnTests(TestCase):
    def test_same_prefix_as_finite_installer(self):
        for cycle in product(product(range(2), repeat=2), repeat=2):
            deck = columns(cycle, 92*5, "python")
            self.assertEqual(deck, west((cycle*3)[:5], "python"))
            self.assertEqual(deck[-113:], columns(cycle, 113, "python"))
            self.assertEqual(deck[-325:], columns(cycle, 325, "python"))

    def test_forever_distinct(self):
        cycle = [(1, 0), (0, 0), (0, 0), (0, 0)]
        n = 1024 if EXE.is_file() else 20
        first = n//2
        ordinary = replay(cycle, 0, n)[1]
        changed = replay(cycle, 0, n, edit=first)[1]
        self.assertEqual(changed[:first+1], ordinary[:first+1])
        self.assertEqual(changed[first+1:], [1-v for v in ordinary[first+1:]])

    def test_new_operand(self):
        cycle = [(0, 0), (0, 1)]
        self.assertEqual(replay(cycle, 1, 7, "python")[1], [1, 0, 0, 1, 0, 1, 0, 1])
        self.assertEqual(replay(cycle, 1, 7, edit=0)[1], [1, 1, 0, 1, 0, 1, 0, 1])
        self.assertEqual(replay(cycle, 1, 0)[1], [1])
        with self.assertRaises(ValueError):
            columns([], 10)
