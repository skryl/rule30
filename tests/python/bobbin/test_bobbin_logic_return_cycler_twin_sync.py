from itertools import product
import unittest

from research.bobbin.logic_return.bobbin_logic_return_cycler_twin_sync import (
    Control, Edge, POP, STAIR, block, compatible, core, cycle, edge, install,
    normalized, paths, recover, reverse, split, successor,
)
from research.forward_loom_bobbin.drift.forward_loom_bobbin_drift import convert


class TestTwinSync(unittest.TestCase):
    def test_install(self):
        for front, mid, last in product(('', '02134', '30334'), repeat=3):
            v = Control(front, mid, last)
            self.assertEqual(normalized(install(v)), v)
        with self.assertRaises(ValueError):
            normalized(Control('', '', ''))

    def test_recover(self):
        for k in range(7):
            stair = STAIR[25-k:]
            front = '3'*(-stair.count('3') % 5)+'10' + stair
            # Avoid extending the staircase into the core.
            if (4-2*k-1) % 5 == 0:
                front = '3'*(-stair.count('3') % 5)+'11' + stair
            key = core(True, 4, front)
            self.assertEqual(len(front)-len(key[1]), k)
            self.assertEqual(recover(*key), front)
        self.assertIsNone(recover(0, ''))

    def test_invert(self):
        for phase in ('', '0', '4', '01142', '414440324424242'):
            for left, right in product(('', '3112', '0103241'), repeat=2):
                end, result = block(phase, left+right)
                cursor, suffix = reverse(end, right)
                middle, head = block(phase, left)
                self.assertEqual(cursor, middle)
                self.assertEqual(result, head+suffix)

    def test_edges(self):
        self.assertEqual(edge(2, '1302413', '').sizes, (625, 0))
        self.assertEqual(edge(1, '', '024').sizes, (0, 625))
        self.assertEqual(edge(0, STAIR, STAIR).sizes, (625, 625))
        for x, y in (('1302413', ''), ('', '024')):
            self.assertFalse(compatible([edge(r, x, y) for r in range(3)]))

    def test_intersection(self):
        p = [Edge('10', '002'), Edge('31000', '0'*25+'21'), Edge('0', '0'*52)]
        self.assertEqual(compatible(p), {2})
        self.assertEqual(compatible(p, True), {1})
        for fail in (Edge('210', '0'*52+'21'), Edge('20', '0'*52+'21'), Edge('0'*60, '')):
            self.assertFalse(compatible(p[:2]+[fail]))

    def test_cut(self):
        self.assertEqual(split('101', '1010004', '10100004'), Control('101', '000', '4'))
        self.assertFalse(split('101', '1010004', '10100104'))
        self.assertFalse(split('101', '1010004', '01010004'))
        self.assertIsNone(cycle(Control('2323434', '', '')))
        self.assertIsNone(cycle(Control('0'*9, '', '')))

    def test_take_in_isolation(self):
        # One pop can print any prescribed successor. The input need
        # not satisfy any other branch or return to its source.
        c = Control('1111', '123', '432')

        def route(a, b, w):
            return ''.join(map(str, convert(tuple(map(int, a)), tuple(map(int, b)), tuple(map(int, w)))))

        v = normalized(Control(*(route(a, b, w) for (a, b), w in zip(paths(False, 0, POP), install(c)))))
        self.assertEqual(successor(v, 0), c)
