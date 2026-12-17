import unittest
from itertools import product

from research.general.orbits.orbits import EXE
from research.tag_relay_apex.launch.tag_relay_apex_launch import EDGE, KEY, VALUES, load, pulse, replay, seed
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS, evolve


class ApexLaunchTest(unittest.TestCase):
    def test_common(self):
        west = load("01001001")
        self.assertEqual(len(west), 1315)
        self.assertEqual(int(west[-27:][::-1], 2), KEY)
        for i in range(16):
            x = seed(i, "01001001")
            self.assertEqual(x.data[:-WIDTHS[i]], west)
            launch = (PHASES[i] << 27) | KEY
            trace = sum((evolve(launch, j) & 3) << (2*j) for j in range(22))
            self.assertEqual(trace, EDGE)
        self.assertEqual(sorted(VALUES), list(range(16)))
        self.assertEqual(len(set(map(pulse, range(16)))), 16)

    def test_input(self):
        for i in (-1, 16):
            with self.assertRaises(ValueError):
                seed(i)
            with self.assertRaises(ValueError):
                pulse(i)
        with self.assertRaises(ValueError):
            load("1002")

    def test_scalar(self):
        self.assertEqual(replay(14, "10000101101", "11", "10101", "python"), 10)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_raw(self):
        for right, target in product(("0", "1", "10011011001"), ("", "1010011011")):
            self.assertEqual(tuple(replay(i, target, "00101", right) for i in range(16)), VALUES)


if __name__ == "__main__":
    unittest.main()
