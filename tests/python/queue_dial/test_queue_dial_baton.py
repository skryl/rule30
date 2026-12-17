import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.queue_dial.baton.queue_dial_baton import replay, route, shift, slots


class Baton(unittest.TestCase):
    def test_angular_step(self):
        self.assertEqual(shift(), 40)

    def test_affine_formula(self):
        for m in range(7):
            P = [2]*m
            for n, q in ((1, 0), (6, 0), (6, 1), (13, 2)):
                u, k = route(P, n, q)
                width = 254+41*m
                self.assertEqual(u, 123+width*(5*q+5))
                self.assertEqual(k, 65+width*(n+5+(3+m)*(5*q+5)))
                self.assertEqual(len(slots(P, "1100"+"0"*n)), width*(n+5))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "large native cones")
    def test_actual_pins(self):
        self.assertEqual(replay([], 1, False)[1:], ("00001", "01", "10"))
        self.assertEqual(replay([], 1, True)[1:], ("10000", "10", "01"))
