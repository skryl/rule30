import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.two.five_rearm.two_five_rearm import Command
from research.two.five_velocity.two_five_velocity import Loop, growing, growth, program, replay


FAST = INVERSE_EXE.is_file() and EXE.is_file()


class VelocityTest(unittest.TestCase):
    def test_fixed_periodic_input(self):
        x, y = (growing(q, backend="python") for q in range(2))
        self.assertEqual((x.start, len(x.left), x.right), (-436, 101, "0"))
        self.assertEqual(x.left, y.left)
        self.assertEqual([j for j in range(-440, 4) if x[j] != y[j]], [0])
        for q in range(2):
            self.assertEqual(growth(q, 6, backend="python", right="001101"),
                             tuple(q*i for i in range(1, 7)))

    def test_balancing_and_size(self):
        small = Loop.tuned(0, 0, 3)
        self.assertEqual((small.pad, small.period), (684, 15172))
        for m in (1, 8, 9, 115, 116, 1000000):
            d = Loop.tuned(15, 64, m)
            self.assertGreaterEqual(d.pad, 0)
            if d.b.count:
                self.assertLess(d.pad, 12928)
            self.assertEqual(d.a.cells+d.b.cells+144+940*m+2*d.pad, d.period)
            self.assertEqual(d.a.ticks+d.b.ticks+82+820*m+d.pad, d.period)
        with self.assertRaises(ValueError):
            Loop.tuned(0, 0, 0)
        with self.assertRaises(ValueError):
            Loop(small.a, small.b, 9)

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_extend_and_edit(self):
        d = Loop(Command(0, 3, 0), Command(0, 2, 0), 3)
        self.assertTrue(program(d, 3).endswith(program(d, 2)))
        x, y = (replay(d, q, 4, right="0110101") for q in range(2))
        self.assertEqual([e.trigger for e in x], [1, 0, 1, 0])
        self.assertEqual([e.trigger for e in y], [0, 1, 0, 1])
        for e in x+y:
            self.assertEqual(e.low, e.trigger*255)
            self.assertEqual(e.high, e.trigger*63)
            self.assertEqual(e.borrow, e.trigger)
            self.assertEqual(e.counts, tuple(e.trigger*i for i in (1, 2, 3)))
            self.assertEqual(e.zero, 1-e.trigger)
            self.assertEqual(e.outgoing, e.trigger)
        edited = replay(d, 0, 4, flip=2, right="0110101")
        self.assertEqual(edited, x[:2]+y[2:])

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_decrement(self):
        for a, b in ((0, 82), (32, 16), (0, 0)):
            d = Loop.tuned(a, b, 2)
            lo, hi = 4**(d.a.k+1), 4**(d.b.k+1)
            for q in range(2):
                r, = replay(d, q, 1)
                self.assertEqual(r.trigger, 1-q)
                self.assertEqual(r.outgoing, int(a+b+q == 0))
                self.assertEqual(r.low+lo*r.high+r.trigger, a+lo*b+lo*hi*r.outgoing)
                self.assertEqual(r.zero, 1-r.borrow)

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_borrow_selects_unbounded_motion(self):
        ds = (Command(0, 2, 0),)
        self.assertEqual(growth(0, 13, ds), tuple(range(1, 14)))
        self.assertEqual(growth(1, 13, ds), (0,)*13)


if __name__ == "__main__":
    unittest.main()
