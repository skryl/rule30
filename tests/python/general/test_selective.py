import unittest
from itertools import product

from research.general.selective.selective import PROGRAMS, State, check, run


class Selective(unittest.TestCase):
    def test_all_inputs(self):
        self.assertEqual(len({p.bits for p in PROGRAMS}), 16)
        for op, p in enumerate(PROGRAMS):
            self.assertTrue(0 < p.lag < p.period <= 8192)
            self.assertTrue(0 < p.bits < 2**38)
            check(op)
            for case in product((0, 1), repeat=6):
                s = State(*case)
                u = s.cycle(op)
                self.assertEqual(u.addr, s.addr ^ (op >> (s.a + 2*s.b) & 1))
                self.assertEqual(u.target(op), s.addr)
                self.assertEqual((u.zero ^ s.zero, u.one ^ s.one), (1-s.addr, s.addr))
                for _ in range(7):
                    u = u.cycle(op)
                self.assertEqual(u, s)

    def test_real_cone(self):
        start = State(1, 1, 0, 0, 0, 0)
        runs = list(run(8, start, 4))
        self.assertEqual([(t, addr, s.zero, s.one, s.addr, value) for _, t, addr, s, value in runs],
                         [(8192, 0, 1, 0, 1, 0), (16384, 1, 1, 1, 0, 0),
                          (24576, 0, 0, 1, 1, 1), (32768, 1, 0, 0, 0, 0)])
        # AND on 10 leaves the pointer at address zero.
        static = list(run(8, start._replace(b=0), 4))
        self.assertEqual([row[2] for row in static], [0]*4)
        self.assertEqual([row[3].one for row in static], [0]*4)
