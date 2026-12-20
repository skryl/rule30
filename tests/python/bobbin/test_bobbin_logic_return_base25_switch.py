from itertools import product
import unittest

from research.bobbin.logic_return.bobbin_logic_return_base25_switch import (
    A, GROW, LEFT, PACKETS, PULSES, RIGHT, UNIT, WEIGHTS, X, code, cost, phases, replay,
)
from research.bobbin.logic_return.bobbin_logic_return_fold import drive


class TestBase25Switch(unittest.TestCase):
    def test_dispatch(self):
        self.assertEqual(X[0][:22], X[2][:22])
        self.assertNotEqual(X[0][22], X[2][22])
        self.assertEqual(X[2], A[2])
        for stage, arms in enumerate(((0, 1), (0, 2))):
            start = stage*22
            for i, m in enumerate(arms):
                self.assertEqual(drive(X[m][start:start+6], LEFT[stage]), (PULSES[i], ''))
                self.assertEqual(drive(PULSES[i], RIGHT[stage]),
                                 (A[m][start+1:start+7], ''))
                self.assertEqual(drive(PULSES[i], '2'), (PULSES[i], '2'))
                for j, row in enumerate(PACKETS):
                    for digit, piece in enumerate(row):
                        self.assertEqual(drive(PULSES[i], piece),
                                         (PULSES[i], str(digit) if i == j else ''))

    def test_lanes(self):
        self.assertEqual(drive(GROW, '2'), (GROW, UNIT))
        for m, count in product(range(3), range(3)):
            q = cost(('', '1'*count))
            a, x, p, e = phases(m, q, count)
            self.assertEqual('0'+e, a+'0')
            self.assertEqual([len(a), len(x), len(p)], [45+2*q]*3)
            if m == 2:
                self.assertEqual(drive(a, ''), (x, ''))
                self.assertEqual(drive(p, '22'), (p, UNIT*2))
            else:
                self.assertEqual(drive(a, UNIT*(25+WEIGHTS[m])), (x, UNIT))
                self.assertEqual(drive(p, '22'), (p, '2'*(2*25**count)))

    def test_code(self):
        words = [''.join(w) for k in range(5) for w in product('01', repeat=k)]
        self.assertEqual(len(set(map(code, words))), len(words))
        for x, y in product(words, repeat=2):
            self.assertEqual(code(x+y), code(x)+25**len(x)*code(y))
        for invalid in ((2, 11, 0), (0, 12, 1), (3, 80, 0), (0, 80, -1)):
            with self.assertRaises(ValueError):
                phases(*invalid)
        with self.assertRaises(ValueError):
            replay('10', '01', ('', '1'), True)

    def test_binary(self):
        for front, pending, empty, x, y, operation in (
                ('10', '01', False, '0', '011', 'pop and push'),
                ('00', '01', False, '0', '01', 'pop and push'),
                ('', '01', False, '10', '', 'change stacks'),
                ('', '', True, '', '', 'drains')):
            r = replay(front, pending, ('', '1'), empty)
            self.assertEqual((r.front, r.pending, r.result), (x, y, operation))
            self.assertEqual(r.sweeps, 103)
