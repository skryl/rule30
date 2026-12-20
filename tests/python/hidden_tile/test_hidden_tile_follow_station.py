"""Three passage times and the distinction between two site-zero readings."""

from itertools import product
import unittest

from research.hidden_tile.follow.hidden_tile_follow_station import PLATES, install, replay
from research.hidden_tile.overview.hidden_tile import _phase


class SiteZero(unittest.TestCase):
    def test_inputs(self):
        base = install(0, 0, 0)
        mask = {i-544 for i in range(298) if (PLATES[0] ^ PLATES[1]) >> i & 1}
        self.assertEqual(len(mask), 74)
        for a, b, c in product(range(2), repeat=3):
            row = install(a, b, c)
            self.assertEqual((row[13], row[-133], row[-400]), (a, b, c))
            diffs = {row.start+i for i, (x, y) in enumerate(zip(row.data, base.data)) if x != y}
            self.assertEqual(diffs, ({13} if a else set()) | ({-133} if b else set())
                             | (mask if c else set()))

    def test_idle_segment(self):
        for plate in PLATES:
            p = plate
            for t in range(17):
                self.assertEqual(p & 3, _phase(0, (49+t)%17) & 3)
                w = p | ((_phase(0, (50+t)%17) & 3) << 298)
                p = (w ^ ((w >> 1) | (w >> 2))) % 2**298
            self.assertEqual(p, plate)

    def test_first_control(self):
        for a, b, c, toggle in product(range(2), repeat=4):
            d = (a | b) ^ toggle
            _, cells, breaks = replay(a, b, c, flip=155 if toggle else None)
            self.assertEqual(cells, (a | b, d & c))
            self.assertEqual(breaks, ((78+17*a, "11", "00"), (231+17*d, "11", "00"),
                                      (504+17*(d & c), "11", "00")))

    def test_late_counterexample(self):
        plain = replay(0, 0, 1, "python")[1:]
        self.assertEqual(replay(0, 0, 1, flip=375)[1:], plain)
        self.assertEqual(plain[1][-1], (504, "11", "00"))
        self.assertEqual(replay(0, 0, 1, "python", flip=155)[2][-1], (521, "11", "00"))


if __name__ == "__main__":
    unittest.main()
