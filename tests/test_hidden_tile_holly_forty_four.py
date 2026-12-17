from pathlib import Path
from re import search
import unittest

from research.hidden_tile.holly_forty_four.hidden_tile_holly_forty_four import (
    ENCODE, PERIOD, WEST, board, certificates, live, replay, states, western_bits,
)


class FortyFourTests(unittest.TestCase):
    def test_paths(self):
        lean = (Path(__file__).resolve().parents[1] / "Rule30" /
                "HiddenTileHollyFortyFourCode.lean").read_text()
        block = lean.split("private def path", 1)[1].split(":= [", 1)[1].split("]", 1)[0]
        self.assertEqual([int(x, 16) for x in block.split(",")], list(certificates()))
        self.assertEqual([live(i) for i in ENCODE], list(range(32)))

    def test_concrete_exterior(self):
        lean = (Path(__file__).resolve().parents[1] / "Rule30" /
                "HiddenTileHollyFortyFourWest.lean").read_text()
        data = int(search(r"private def data : Nat := (0x[0-9a-f]+)", lean)[1], 16)
        bits = western_bits()
        out = int(bits, 2) | ((states()[0][0] & 4095) << len(bits))
        self.assertEqual(data, out)
        self.assertEqual(len(bits), WEST+PERIOD+36)
        x = board(0)
        for v in range(32):
            y = board(v)
            self.assertEqual((x.left, x.start, x.data[:WEST], x.right),
                             (y.left, y.start, y.data[:WEST], y.right))

    def test_all_values(self):
        for v in range(32):
            _, bits = replay(v, laps=3)
            self.assertEqual(v, int("".join(bits[::-1]), 2))

    def test_alternate_east(self):
        for tail in ("1", "0011011"):
            for v in (0, 1, 2, 11, 28, 31):
                replay(v, laps=8, right=tail)


if __name__ == "__main__":
    unittest.main()
