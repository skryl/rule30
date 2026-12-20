from itertools import product
import unittest

from research.bobbin.logic_return.bobbin_logic_return_ages import UNIT
from research.bobbin.logic_return.bobbin_logic_return_seed import (
    DRAIN, FINAL, IDLE, JUMP, Program, candidate, charge, closed, constraints, cycle,
    drive, packed, passes, rebuild, shifted, trial, unpack, wires,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, send


class TestSeed(unittest.TestCase):
    def test_normalization(self):
        for n in range(5):
            for w in product(range(5), repeat=n):
                p, u = send(1, w)
                q, v = send(0, w)
                self.assertEqual(p, (q+1) % 5)
                self.assertEqual(''.join(map(str, v)), shifted(''.join(map(str, u)), 4))
        self.assertEqual(constraints().split()[1:], [IDLE, DRAIN, FINAL[1], FINAL[0]])

    def test_unpack(self):
        for middle in ('', '1', '2223', '3010', '222221'):
            for last in ('', '22', '2222', '1222', '411022101'):
                c = Program(middle, last)
                self.assertEqual(unpack(packed(c, 3), packed(c, 81)), c)

    def test_trial(self):
        for x in ('', '321', '000222111'):
            s = State(3, tuple(map(int, UNIT*81+x)))
            for _ in range(162):
                s = send(s.write, s.ones)
            self.assertEqual(trial(x), ''.join(map(str, s.ones[18:])))

    def test_routes(self):
        for n in range(1, 8):
            for j in range(n):
                rules = tuple(str(k) for k in range(n))
                paths = cycle(rules, j, '', lambda r, u: u+r)
                start = (j+1) % n
                for i in range(n):
                    self.assertEqual(paths[i], ''.join((rules*2)[start:n+i]))

    def test_windows(self):
        for w in (('', ''), ('0', '1'), ('', '011'), ('01', '10')):
            for b in (0, 1):
                s, phases, t = wires(w, b)
                self.assertEqual(len(s), len(phases))
                self.assertEqual(len(s), len(t))
                self.assertEqual(phases.count(JUMP), len(w[b])*2)
                self.assertEqual(drive(phases, '2'), (phases, '2'*25**len(w[b])))
        self.assertEqual([charge(('0', '1'), b) for b in (0, 1)], [16, 6])

    def test_obstructions(self):
        table = ('01', '', '0')
        for w in ('', '0', '3', '4123', '30212300443040'):
            self.assertFalse(passes(w))
            self.assertFalse(candidate(table, 2, w))
            plan = rebuild(table, 2, w)
            self.assertEqual(len(plan.active), len(table))
            self.assertFalse(closed(table, plan))

    def test_bad_seed(self):
        for table, j, seed in (((), 0, ''), (('',), 0, '1'), (('1',), -1, '1'),
                              (('1',), 0, '5'), (('2',), 0, '3')):
            with self.assertRaises(ValueError):
                candidate(table, j, seed)
