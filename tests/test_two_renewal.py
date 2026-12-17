from itertools import product
from math import gcd, lcm
from unittest import TestCase, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.double.live_grid.double_live_grid import State
from research.two.renewal.two_renewal import due, horizon, install, periodic, program, replay, script, stationary, table


class RenewalTest(TestCase):
    def test_source(self):
        for a, b in product(range(5), repeat=2):
            ops = table(a, b)
            self.assertEqual(len(ops), a+b+4)
            for x, y in product(range(7), repeat=2):
                s = State(0, x, y)
                for i in range(horizon(a, b, x, y)):
                    self.assertEqual(s.pc, 0)
                    self.assertEqual(s.x == 0, due(a, x, i))
                    self.assertEqual(s.y == 0, due(b, y, i))
                    s = s.step(ops).step(ops)
                    while s.pc >= 4:
                        s = s.step(ops)
                    if s.pc == 3:
                        break
                self.assertEqual(s.pc == 3, (x-y) % gcd(a+1, b+1) == 0)
                if x == a and y == b:
                    self.assertEqual(i+1, lcm(a+1, b+1))

    @skipUnless(INVERSE_EXE.is_file(), "requires preload_fast for long cones")
    def test_raw(self):
        for a, b, x, y in [(0, 0, 0, 0), (1, 2, 1, 2), (2, 3, 2, 0), (3, 1, 3, 0),
                           (1, 3, 8, 2), (1, 2, 7, 1)]:
            n = horizon(a, b, x, y, reserve=True)
            row = install(program(a, b, x, y, reserve=True))
            self.assertLessEqual(len(row.data), 13365+844*n)
            self.assertEqual((len(row.left), row.right), (12238, "0"))
            r = replay(row, n)
            self.assertEqual(r.x, tuple(due(a, x, i) for i in range(n)))
            self.assertEqual(r.y, tuple(due(b, y, i) for i in range(n)))
            joint = [k for k in range(n) if r.x[k] and r.y[k]]
            self.assertEqual(r.hits, tuple(52*k+26 for k in joint[:1]))
            self.assertEqual(r.packets, tuple(0 if joint and i > joint[0] else 4
                                              for i in range(n+1)))
            if joint:
                for bit in range(2):
                    edited = replay(row, n, flip=2*joint[0]+bit)
                    self.assertEqual((edited.x, edited.y), (r.x, r.y))
                    self.assertEqual(edited.hits, (r.hits[0]+52*lcm(a+1, b+1),))

    @skipUnless(INVERSE_EXE.is_file(), "requires preload_fast for long cones")
    def test_periodic_exceptions(self):
        f, g = periodic([1], [1, 0]), periodic([0, 0], [0, 0, 1])
        n = 2+2*3
        row = install(script(f, g, n))
        r = replay(row, n)
        self.assertEqual(r.hits, (52*7+26,))
        self.assertEqual(replay(row, n, flip=1).hits, (26,))
        self.assertEqual(replay(row, n, flip=14).hits, ())

    def test_coprimality_stationary(self):
        for a, b in [(0, 1), (1, 1), (1, 2), (3, 1)]:
            r = stationary(program(a, b, a, 0))
            self.assertEqual(r.hits, (r.date,) if gcd(a+1, b+1) == 1 else ())
