import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_nine_edit.hidden_tile_holly_nine_edit import diagnostic
from research.general.orbits.orbits import EXE


class NineEditTests(unittest.TestCase):
    def test_domain(self):
        with self.assertRaises(ValueError):
            diagnostic(-1)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_sensor(self):
        _, tick, words, first = diagnostic()
        self.assertEqual((tick, first), (36861, 185743))
        self.assertEqual(words[1], "0000")
        self.assertEqual(words[-1], "")


if __name__ == "__main__":
    unittest.main()
