from itertools import product
from unittest import TestCase

from research.bobbin.logic_return.bobbin_logic_return import replay
from research.bobbin.logic_return.bobbin_logic_return_complexity_rows import (
    depth, install, layout, length,
)


class ExplicitTests(TestCase):
    def test_nand(self):
        pins = layout((0, 1))
        self.assertEqual(set(x for x in pins if type(x) is int), {0, 1})
        self.assertEqual(len(pins), length((0, 1)))
        for bits in ('00', '01', '10', '11'):
            queue = install(pins, bits)
            _, answer = replay(queue, 3)
            self.assertEqual(answer[-5:], '10000' if bits == '11' else '00100')

    def test_shared_projection(self):
        # NAND(NAND(x,y), NAND(z,1)) = (x AND y) OR z.
        e = ((0, 1), (2, True))
        pins = layout(e)
        self.assertEqual(depth(e), 2)
        self.assertEqual(len(pins), length(e))
        for x, y, z in product(range(2), repeat=3):
            _, answer = replay(install(pins, f'{x}{y}{z}'), 4)
            self.assertEqual(int(answer[-3]), (x & y) | z)

    def test_unbalanced(self):
        for e in [False, True, 0, (0, (False, 1)), ((0, 1), 0)]:
            pins = layout(e)
            self.assertEqual(len(pins), length(e))
            self.assertLessEqual(length(e), 5*(60**(depth(e)+1)+1))
            if not isinstance(e, tuple):
                for b in '01':
                    _, result = replay(install(pins, b), 2)
                    self.assertEqual(result[-3], str(int(e)) if type(e) is bool else b)

    def test_growth_and_errors(self):
        e = 0
        for i in range(12):
            e = (e, i)
            self.assertLessEqual(length(e), 5*(60**(depth(e)+1)+1))
        self.assertRaises(ValueError, depth, (0,))
        self.assertRaises(ValueError, depth, -1)
        self.assertRaises(ValueError, install, (), 'x')
