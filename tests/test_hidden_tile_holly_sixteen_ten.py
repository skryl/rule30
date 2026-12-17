import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_sixteen_ten.hidden_tile_holly_sixteen_ten import ARRIVE, BEAT, KEY, TAPS, replay, trace
from research.hidden_tile.holly_sixteen_pass.hidden_tile_holly_sixteen_pass import DELAY
from research.general.orbits.orbits import EXE


class SixteenTenTests(unittest.TestCase):
    def test_catalog(self):
        self.assertEqual(len(set(TAPS)), 10)
        self.assertEqual(set(ARRIVE), set(range(10)))
        self.assertEqual(tuple(DELAY[i] for i in KEY), (0, 2, 6, 8, 9, 10, 11, 13, 14, 15))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_each_input(self):
        for i in range(10):
            with self.subTest(i=i):
                self.assertEqual(replay(i, right="1110010")[1], (i, ARRIVE[i]))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_repeated(self):
        self.assertEqual(replay(1, 3, right="1001")[1], (1, 9, 5, 1))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_sensor(self):
        quiet = trace(1)
        for i in range(2, 10):
            self.assertEqual(trace(i, right="00101"), quiet)
        self.assertEqual(quiet[BEAT], "1")
        self.assertEqual(trace(0), quiet[:BEAT]+"0"+quiet[BEAT+1:])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay(10)
        with self.assertRaises(ValueError):
            replay(3, 0)


if __name__ == "__main__":
    unittest.main()
