"""The three-input pulse actually enters a fresh command field."""

from itertools import product
import unittest

from research import REPO_ROOT
from research.hidden_tile.follow.hidden_tile_follow_bridge import LINK, install, replay


class Bridge(unittest.TestCase):
    def test_bridge_constant(self):
        source = (REPO_ROOT/"Rule30/HiddenFollowPhaseBridgeCheck.lean").read_text()
        self.assertIn(hex(LINK), source)

    def test_independent_bits(self):
        fixed = install(0, 0, 0, 0, "001", "110")
        for a, b, c, f in product(range(2), repeat=4):
            row = install(a, b, c, f, "001", "110")
            self.assertEqual((row.start, len(row.data)), (fixed.start, len(fixed.data)))
            self.assertEqual([row[x] for x in (13, -133, -400, -2097)], [a, b, c, 1-f])
            self.assertEqual(row.data[:-3768-44], fixed.data[:-3768-44])
            self.assertEqual(row.data[-1737-44:-544-44], fixed.data[-1737-44:-544-44])

    def test_control_and_intervention(self):
        for a, b, c, f, flip in product(range(2), repeat=5):
            d = a | b
            e = (d ^ flip) & c
            result = ((d, e), [
                (-1737, 1409+12*e, "high" if e else "low"),
                (-5442, 4213+34*(e & f), "low"),
            ])
            for backend in ("packed", "auto"):
                self.assertEqual(replay(a, b, c, f, flip=flip, backend=backend)[1:], result)

    def test_further_records(self):
        u, v = "0110", "1101"
        for f, flip in product(range(2), repeat=2):
            result = replay(1, 0, 1, f, u, v, flip=flip)
            dt = 34*(f & (1-flip))
            self.assertEqual(result[2][-1], (-28386, 21547+dt, "low"))


if __name__ == "__main__":
    unittest.main()
