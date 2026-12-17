import unittest

from research.general.branches.branch import INVERSE_EXE
from research.forward_loom_braid.bell110_clock.forward_loom_braid_bell110_clock import PERIOD, WORD, hits, replay
from research.general.orbits.orbits import EXE


class Words(unittest.TestCase):
    def test_final_window(self):
        self.assertEqual(hits("00"+WORD), (2,))
        self.assertEqual(hits(WORD[1:]), ())


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs orbit_fast and preload_fast")
class Orbit(unittest.TestCase):
    def test_reference(self):
        r = replay(1, 1, east="110011", right="0011")
        self.assertEqual((r.starts_checked, r.missing_highs, r.marks), (69936, (), ()))

    def test_signal(self):
        r = replay(2, 0, right="01011")
        self.assertEqual(r.missing_highs, (1331, PERIOD+1331))
        self.assertEqual(r.marks, (1321, PERIOD+1321))

    def test_startup(self):
        r = replay(3, 1, flip=[1], right="00101")
        self.assertEqual(r.starts_checked, 3*PERIOD)
        self.assertEqual(r.marks, (PERIOD+1321, 2*PERIOD+1321))


if __name__ == "__main__":
    unittest.main()
