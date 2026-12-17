import unittest

from research.general.branches.branch import INVERSE_EXE
from research.forward_loom_braid.bell110_clock.forward_loom_braid_bell110_literal import ROW_WORD, WORD, check_strip, replay
from research.general.orbits.orbits import EXE


class Words(unittest.TestCase):
    def test_six_free_cells(self):
        for n in range(64):
            state = int(ROW_WORD[::-1], 2) | n << 19
            for i, b in enumerate(WORD):
                self.assertEqual((state >> (12-i)) & 1, int(b))
                state ^= (state >> 1) | (state >> 2)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs orbit_fast and preload_fast")
class Orbit(unittest.TestCase):
    def test_strip(self):
        check_strip()

    def test_both(self):
        for d in (0, 1):
            result = replay(2, d, east="10001", right="11010")
            self.assertEqual(result.starts_checked, 139872)
            self.assertEqual(result.spatial, () if d else (1321, 71257))
            self.assertEqual(result.spatial, result.vertical)


if __name__ == "__main__":
    unittest.main()
