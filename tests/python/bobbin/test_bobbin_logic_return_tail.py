"""Exact binary five-rule source checks for the two stacks."""

from itertools import product
import unittest

from research.bobbin.logic_dial.bobbin_logic_dial import Binary
from research.bobbin.logic_return.bobbin_logic_return_ages import A, X, UNIT, value
from research.bobbin.logic_return.bobbin_logic_return_tail import (
    JUMP, cost, mark, matches, paths, replay, stack,
)
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


class Tail(unittest.TestCase):
    def test_paths(self):
        def sends(s, u, t, v):
            self.assertEqual(drive(tuple(map(int, s)), tuple(map(int, u))),
                             (tuple(map(int, t)), tuple(map(int, v))))

        for q in range(3):
            for b, (s, t) in enumerate(paths(q)):
                self.assertEqual(len(s), 75+37*q)
                self.assertEqual(len(t), len(s))
                a, x = A[b][:7]+t[:-1], X[b][:6]+s
                sends(a, UNIT*(1 if b else 3), x, '')
                sends(x, UNIT*5, x, UNIT)
            for n in range(q+3):
                h = (JUMP*n).ljust(75+37*q, '1')
                sends(h, '2', h, '2'*(5**n))

    def test_arithmetic(self):
        for n in range(5):
            for f in product('01', repeat=n):
                app = ''.join(f)
                y = '0010'
                a = mark(app[::-1])
                self.assertEqual(stack((y+app)[::-1]),
                                 5**len(a)*stack(y[::-1])+value(a))
                self.assertEqual(cost(('', app)), max(0, 2*n-2))

    def test_compressed_read(self):
        raw = Binary()
        d = raw.literal('10100')
        for _ in range(60):
            d = raw.join(d, d)
        node = raw.join(d, raw.literal('000'))
        self.assertTrue(matches(raw, node, 0, [('02', 2**60)]))
        self.assertFalse(matches(raw, node, 0, [('02', 2**60-1), ('03', 1)]))
        self.assertFalse(matches(raw, node, 1, [('02', 2**60)]))

    def test_call(self):
        a = replay('00', '01', ('', '1'))
        b = replay('10', '01', ('', '1'))
        self.assertEqual((a.sweeps, a.front, a.pending), (162, '0', '01'))
        self.assertEqual((b.sweeps, b.front, b.pending), (162, '0', '011'))

    def test_boundary(self):
        a = replay('', '011', ('', '1'))
        b = replay('', '', ('', '1'), empty=True)
        self.assertEqual((a.sweeps, a.front, a.pending), (81, '110', ''))
        self.assertEqual((b.sweeps, b.result), (81, 'drains'))


if __name__ == '__main__':
    unittest.main()
