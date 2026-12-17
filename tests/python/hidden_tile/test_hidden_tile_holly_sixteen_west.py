from pathlib import Path
import unittest

from research.hidden_tile.holly_sixteen_west.hidden_tile_holly_sixteen_west import (
    PERIOD, PHASES, WEST, board, replay, western_bits,
)
from research.general.orbits.orbits import EXE


class SixteenWestTests(unittest.TestCase):
    def test_certificate(self):
        source = Path(__file__).resolve().parents[3] / "Rule30" / "HiddenTileHollySixteenWest.lean"
        value = int(source.read_text().split("private def data : Nat := ", 1)[1].splitlines()[0], 16)
        self.assertEqual(value, int(western_bits(), 2) | (PHASES[0] << (WEST+PERIOD+32)))

    def test_common_exteriors(self):
        a = board(0)
        for i in range(16):
            b = board(i)
            self.assertEqual((b.left, b.right), (a.left, "0"))
            self.assertEqual(len(b.left), PERIOD)
            self.assertEqual(len(b.data), WEST+38)
            self.assertEqual(a.data[:WEST], b.data[:WEST])

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast")
    def test_spin_past_period(self):
        self.assertGreater(23*2800, WEST+PERIOD)
        self.assertEqual(replay(3, 2800)[1], PHASES[3])

    def test_boundary(self):
        self.assertEqual(replay(1, 1)[1], PHASES[2])
        with self.assertRaises(ValueError):
            board(-1)
        with self.assertRaises(ValueError):
            replay(2, 0)


if __name__ == "__main__":
    unittest.main()
