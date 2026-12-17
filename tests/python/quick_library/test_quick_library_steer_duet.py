import unittest

from research.general.orbits.orbits import sample
from research.quick_library.steer.quick_library_steer import WEST_TAIL
from research.quick_library.steer_duet.quick_library_steer_duet import CODES, flight, replay
from research.general.rule30.rule30 import Row


class DuetTests(unittest.TestCase):
    def test_all_phases(self):
        for mode, low in (("fast", 5), ("slow", 1)):
            for j in range(low, low+137):
                suffix = ("011"*(j%11))+"1"
                self.assertEqual(replay(mode, j, suffix)[1], (mode, flight(mode, j)))

    def test_escape(self):
        self.assertIsNone(replay("escape", 11)[1])
        self.assertIsNone(replay("escape", 680, "1010111100")[1])

    def test_same_time(self):
        for n in (0, 1, 3):
            t = 2303+2470*n
            for mode, j, bit in (("fast", 680+722*n, "1"), ("slow", 543+585*n, "0")):
                self.assertEqual(replay(mode, j)[1], (mode, t))
                row = Row(CODES[mode], j, WEST_TAIL)
                self.assertEqual(sample(row, [(t, 1, 1)], "auto")[1][0], bit)


if __name__ == "__main__":
    unittest.main()
