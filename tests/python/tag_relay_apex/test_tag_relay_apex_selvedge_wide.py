"""Additional multiples of 101 spins preserve the exact background phase."""
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.tag_relay_apex.selvedge.tag_relay_apex_selvedge import panel, spin
from research.tag_relay_apex.selvedge_wide.tag_relay_apex_selvedge_wide import replay, stack, suffix, timing


class Geometry(unittest.TestCase):
    def test_residue(self):
        ks = (0, 2)
        a, b = timing(ks, 0)
        for r in (0, 1, 2, 24, 1001):
            c, u = timing(ks, r)
            self.assertEqual((c, u), (a+101*r, b+8686*r))
            self.assertEqual(((3966+25*u) % 101, u % 101), (46, 25))

    def test_merged_chain(self):
        for c in (0, 1, 2, 3, 9, 12):
            self.assertEqual(stack(c, "python"), spin(c))

    def test_bad_inputs(self):
        self.assertRaises(ValueError, timing, (), -1)
        self.assertRaises(ValueError, stack, -1)
        self.assertRaises(ValueError, replay, (), 1, 2, following=2422)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(),
                     "build orbit_fast and preload_fast to check the shifted orbit")
class Physical(unittest.TestCase):
    def test_suffix(self):
        ks = (0,)
        r = suffix(ks, 11, 0)
        p = panel(ks)
        self.assertEqual(r.start, -3966-p.landing)
        self.assertTrue(p.board(11).data.endswith(r.data))
        self.assertEqual(replay(ks, 11, 0)[1:], ((11, 5), p.end_time))

    def test_longer(self):
        _, path, end = replay((), 5, 1, following=2421)
        self.assertEqual((path, end), ((5,), 19170+8686))


if __name__ == "__main__":
    unittest.main()
