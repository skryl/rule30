"""Unedited stationary samples of the arithmetic head and silent closure."""

from itertools import product
import unittest

from research.quad.branch import quad_branch as branch
from research.quad.threshold import quad_threshold as m
from research.quad.tally import quad_tally as tally
from research.general.orbits.orbits import EXE


class ThresholdTests(unittest.TestCase):
    def test_program(self):
        for w in ((), ('inc',), ('dec', 't11'), ('s00', 's01', 't00')):
            slots = m.code(w)
            self.assertEqual(len(slots), 629*len(w)+17)
            self.assertEqual(len(slots) % 17, 0)
            self.assertEqual(m.total(slots), 592*m.total(w)-2)
            self.assertEqual(slots[-37*len(w)-15:], (m.PAUSE,)*(37*len(w)+15))

    def test_waiting(self):
        for c in tally.ROUTES:
            row = int((tally.card(c) + tally.card('00'))[::-1], 2)
            for _ in range(46):
                candidates = (1 << 2524) - 1
                x = row
                for i, bit in enumerate(m.PATTERN):
                    lane = x >> (12-i)
                    candidates &= lane if bit == '1' else ~lane
                    x ^= (x >> 1) | (x >> 2)
                self.assertEqual(candidates, 0)
                row ^= (row >> 1) | (row >> 2)

    def test_marker(self):
        x = int(tally.MARK[0][::-1], 2)
        result = []
        for t in range(13):
            result.append(str(x >> (24-t) & 1))
            x ^= (x >> 1) | (x >> 2)
        self.assertEqual(''.join(result), m.PATTERN)

    def test_reference(self):
        run = m.replay((), backend='python')
        self.assertEqual(run['first_start'], 65596)
        self.assertEqual(run['first_complete'], 65608)

    @unittest.skipUnless(EXE.is_file() and branch.PRELOAD.is_file(), 'native runners required')
    def test_crossing(self):
        for x, y in product(('t00', 't10'), repeat=2):
            ops = (x, 'dec', 'dec', y) + (m.PAUSE,)*6
            _, bits = m.trace(m.cone(ops), 'auto')
            self.assertEqual(bits.find(m.PATTERN), 3864*len(ops)-92)

    @unittest.skipUnless(EXE.is_file() and branch.PRELOAD.is_file(), 'native runners required')
    def test_silent(self):
        ops = ('inc',)*84
        _, bits = m.trace(m.cone(ops, 120), 'auto')
        self.assertNotIn(m.PATTERN, bits)
        self.assertEqual(bits[-102:], bits[-17:]*6)

    def test_validation(self):
        with self.assertRaises(ValueError):
            m.code(('sense',))
        with self.assertRaises(ValueError):
            m.replay((), extra=-1)


if __name__ == '__main__':
    unittest.main()
