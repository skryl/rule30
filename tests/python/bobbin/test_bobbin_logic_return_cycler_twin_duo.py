from itertools import product
import unittest

from research.bobbin.logic_return.bobbin_logic_return_cycler_twin_duo import (
    Frame, Move, block, clock, images, layouts, passage, passes, successors, sweep,
)
from research.bobbin.logic_return.bobbin_logic_return_cycler_twin_wave import LEFT, RIGHT


class TestTwinDuo(unittest.TestCase):
    def test_adjust(self):
        f = Frame('3221', '142', '03', '343', '211')
        for x, y in product(range(4), repeat=2):
            g = f.adjust(3, 1, 2, 4)
            self.assertEqual(g.word(x, y), f.word(3*x+1, 2*y+4))
            self.assertEqual(sweep(3, g.word(x, y)), sweep(3, g.normalize().word(x, y)))

    def test_observation(self):
        f = Frame('33', '', '', '', '')
        self.assertEqual(clock(2, f), ('41', '11'))
        self.assertTrue(passage(2, f, None))
        self.assertFalse(passage(2, f, f))
        self.assertFalse(passage(0, f, None))
        # The full word returns unchanged, but the front is too short.
        g = Frame('', '', LEFT[1:]+RIGHT, '', '')
        self.assertFalse(passage(7, g, g))

    def test_reconstruction(self):
        source = Frame('33322', '0', '', '0', '')
        target = Frame('', '0', '', '0', '')
        for shape in ((2, 0, 3, 0), (5, 1, 1, 2), (1, 0, 5, 1)):
            f = source.adjust(*shape)
            self.assertEqual(clock(2, f), ('42', '24'))
            options = list(successors(2, f, *shape))
            self.assertIn(target.normalize(), options)
            for g in options:
                self.assertTrue(passage(2, f, g.adjust(*shape)))
            for x, y in ((0, 4), (6, 4), (2, 0)):
                out, z = block('42', '2'+f.word(x, y))
                self.assertEqual((out, z), ('24', '2'+target.adjust(*shape).word(x, y)))
        self.assertFalse(list(successors(2, source, 3)))
        with self.assertRaises(ValueError):
            list(successors(2, source, 0))

    def test_clock(self):
        f = Frame('33322', '3', '', '', '')
        self.assertIsNone(images(2, f, True))

    def test_search(self):
        # The data-free loop suffices for this total no-op table.
        table = {(0, b): Move(0, b, False) for b in range(2)}
        f = Frame(LEFT[1:]+RIGHT, '', '', '', '')
        result = next(layouts(table, 0, f, 7, 2, 7))
        self.assertTrue(passes(table, result, 2, 7))
        self.assertTrue(all(passage(7, f, g) for g in result.values()))
        self.assertFalse(list(layouts(table, 0, f, 1, 2, 7)))
        with self.assertRaises(ValueError):
            next(layouts(table, 1, f, 7, 2, 7))
