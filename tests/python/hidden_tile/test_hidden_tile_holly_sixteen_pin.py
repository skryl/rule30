import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_sixteen_pin.hidden_tile_holly_sixteen_pin import EDIT, LAP, PERIOD, experiment
from research.general.orbits.orbits import EXE


class SixteenPinTests(unittest.TestCase):
    def test_invalid(self):
        with self.assertRaises(ValueError):
            experiment("111")
        with self.assertRaises(ValueError):
            experiment("1011", -1)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_no_survivor(self):
        _, original, changed, losses, starts = experiment("011", right="10100111")
        self.assertEqual(EDIT, 39550)
        self.assertEqual(original[:4], ("011", "11", "1", "011"))
        self.assertEqual(changed, ("011", "11", "1", "", "", "", ""))
        self.assertEqual(losses, (41132, 41132+PERIOD, 41132+2*PERIOD))
        self.assertEqual(starts, (40442, 40442+PERIOD, 40442+2*PERIOD))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_survivor_later(self):
        _, original, changed, losses, starts = experiment("1011", 1)
        self.assertEqual(original[:6], changed[:6])
        self.assertEqual(original[6], "1011")
        self.assertEqual(changed[6:], ("1", "", "", ""))
        self.assertEqual(losses, (LAP+54395, LAP+54395+PERIOD))
        self.assertEqual(starts, (LAP+53705, LAP+53705+PERIOD))


if __name__ == "__main__":
    unittest.main()
