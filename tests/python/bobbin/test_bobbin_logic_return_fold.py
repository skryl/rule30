from itertools import product
import unittest

from research.bobbin.logic_return.bobbin_logic_return_ages import UNIT
from research.bobbin.logic_return.bobbin_logic_return_fold import (
    Program, candidate, closed, encode, fixed, passes, rebuild, sends_to, shifted, spell, split,
    successor, sweep, trial, wire,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send


class TestFold(unittest.TestCase):
    def test_spell(self):
        for n in range(4):
            for u in product('01234', repeat=n):
                w = ''.join(u)
                for q in range(5):
                    v = spell(q, w)
                    for p in range(5):
                        self.assertEqual(sweep(p, v), ((q+p) % 5, shifted(w, p)))

    def test_normalization(self):
        for u in ('', '04', '204030', '4441241233', '00333330022'):
            canonical = spell(*sweep(0, u))
            for p in range(5):
                self.assertEqual(sweep(p, '2340'+u+'33'), sweep(p, '2340'+canonical+'33'))
        self.assertTrue(sends_to('1', '2', '1', '233333'))
        self.assertFalse(sends_to('1', '2', '1', '23333'))

    def test_combined(self):
        for middle in ('', '0400', '1211', '2223'):
            for last in ('', '0', '2222', '3132'):
                c = Program(middle, last)
                m, l = encode(c)
                p, short = sweep(0, m+l)
                q, long = sweep(0, m+'2'+l)
                self.assertEqual(p, 4)
                self.assertEqual(q, p)
                self.assertEqual(split(short, long), c)
                self.assertEqual(short, middle+shifted(last, 1))

    def test_trial(self):
        for u in ('', '211', '043212304'):
            p, w = 3, tuple(map(int, UNIT+spell(4, u)))
            for _ in range(82):
                p, w = send(p, w)
            self.assertEqual(trial(u), ''.join(str((i+2) % 5) for i in w))

    def test_filter_invariant(self):
        for k in (0, 1, 2, 3, 16):
            for m in (0, 2):
                _, p, t = wire(('', '1'*k), m)
                self.assertEqual((p[:72], t[:72]), fixed(m))

    def test_successor(self):
        for u in ('1', '20', '12303', '14004331'):
            w = spell(3, u)
            v = tuple(map(int, w))
            for p in (0, 4, 1, 3):
                _, v = send(p, v)
            self.assertEqual(successor(3, '0413', u), ''.join(map(str, send(0, v).ones)))

    def test_rejections(self):
        for table, j in ((('1',), 0), (('', '01', '1'), 1)):
            for w in ('', '0', '11', '2124133221'):
                self.assertFalse(passes(w))
                self.assertFalse(candidate(table, j, w))
                self.assertFalse(closed(table, rebuild(table, j, w)))
        for table, j, z in [((), 0, ''), (('',), 0, '1'), (('1',), -1, ''), (('1',), 0, '5')]:
            with self.assertRaises(ValueError):
                candidate(table, j, z)
