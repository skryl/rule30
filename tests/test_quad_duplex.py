"""Exact cones for selecting, retaining and rewriting both members of a pair."""

from itertools import product
import unittest

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.quad.duplex import quad_duplex as d


def word(a, n):
    return f'{a:0{n}b}'[::-1]


def batch(inputs, width, ticks):
    """Use disjoint cones, one for each independent upper continuation."""
    windows = [(ticks, width*i+ticks, width-2*ticks) for i in range(len(inputs))]
    return sample(Row(''.join(inputs)), windows)[1]


class DuplexTests(unittest.TestCase):
    def test_first_cone(self):
        cases = list(product(range(16), range(2), range(2), range(2), range(16)))
        rows = []
        for f, x, q, b, high in cases:
            rows.append(word(d.TABLES[f][4+x], 18)+word(d.BASE[b], 18)+
                        f'{q ^ b}1'+word(high, 4))
        middle = batch(rows, 42, 2)
        for bits, (f, x, q, b, _) in zip(middle, cases):
            self.assertEqual((int(bits[16]), int(bits[14]), int(bits[32])),
                             (x, d.TABLES[f][1], q ^ b))
        for u, v in product(range(2), repeat=2):
            changed = []
            for line in middle:
                a = list(line)
                a[16] = str(int(a[16]) ^ u)
                a[32] = str(int(a[32]) ^ v)
                changed.append(''.join(a))
            expected = [word(d.TABLES[f][2+(x ^ u)], 18)+f'{q ^ v}1'
                        for f, x, q, b, _ in cases]
            self.assertEqual(batch(changed, 38, 9), expected)

    def test_second_cone(self):
        cases = list(product(range(16), range(2), range(2), range(16)))
        rows = []
        for f, x, q, high in cases:
            rows.append(word(d.TABLES[f][6], 18)+word(d.TABLES[f][2+x], 18)+
                        f'{q}1'+word(high, 4))
        middle = batch(rows, 42, 2)
        for bits, (f, x, q, _) in zip(middle, cases):
            self.assertEqual((int(bits[34]), int(bits[32])), (x ^ (1-q), d.TABLES[f][1] ^ q))
        for w in range(2):
            changed, expected = [], []
            for line, (f, x, q, _) in zip(middle, cases):
                a = list(line)
                a[32] = str(int(a[32]) ^ w)
                changed.append(''.join(a))
                bias = d.TABLES[f][0]
                expected.append(word(d.BASE[bias], 18)+f'{(f >> (2*x+(q ^ w)) & 1) ^ bias}1')
            self.assertEqual(batch(changed, 38, 9), expected)

    def test_walls(self):
        a = d.initial(0, '110061')
        b = d.initial(1, '110061')
        self.assertEqual(a.start, -4*d.PERIOD)
        self.assertEqual(a.left, d.initial(0, '').left)
        self.assertEqual([i for i in range(a.start, 50) if a[i] != b[i]], [18])
        self.assertEqual(a.right, '0')

    def test_all_tables_in_one_program(self):
        program = ''.join(f'{f:x}{(f >> 1) & 1}' for f in range(16))
        for q in (0, 1):
            observed = d.replay(q, program, 64)[1]
            self.assertEqual([r[2] for r in observed[:16]], list(range(16)))
            self.assertEqual(observed, d.replay(q, program, 64, 'python')[1])
            self.assertEqual([r[-1] for r in observed[16:]], [observed[15][-1]]*48)

    def test_control_path(self):
        for program in ('116081', '1001e151b0', '61e161'):
            for i in range(len(program)//2):
                for kind in ('store', 'control', 'rewrite'):
                    edited = d.replay(0, program, 12, flip=(i, kind))[1]
                    self.assertEqual(edited, d.replay(0, program, 12, 'python', flip=(i, kind))[1])
        ordinary = d.replay(0, '116081', 12)[1]
        store = d.replay(0, '116081', 12, flip=(0, 'store'))[1]
        rewrite = d.replay(0, '116081', 12, flip=(0, 'rewrite'))[1]
        self.assertEqual([r[-1] for r in ordinary], [0]*12)
        self.assertEqual([r[-1] for r in store], [1]*12)
        self.assertEqual(rewrite[1:], ordinary[1:])

    def test_invalid(self):
        for program in ('1', 'f2', '0Z', 'k0'):
            with self.assertRaises(ValueError):
                d.initial(0, program)
        with self.assertRaises(ValueError):
            d.initial(2, '01')
        with self.assertRaises(ValueError):
            d.replay(0, '', 0)
        with self.assertRaises(ValueError):
            d.replay(1, '60', 3, flip=(1, 'x'))


if __name__ == '__main__':
    unittest.main()
