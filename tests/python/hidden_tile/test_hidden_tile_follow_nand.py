"""Independent clocked commands and physical NAND updates on one orbit."""

from itertools import product
import unittest

from research import REPO_ROOT
from research.general.orbits.orbits import EXE, sample
from research.hidden_tile.follow.hidden_tile_follow_eight import convert
from research.hidden_tile.follow.hidden_tile_follow_nand import install, layers, replay
from research.hidden_tile.follow.hidden_tile_follow_nand_proof import lean


class Line(unittest.TestCase):
    def test_certificates(self):
        root = REPO_ROOT / "Rule30"
        self.assertEqual(lean(), (root / "HiddenFollowNandCheck.lean").read_text())
        for suffix in ("", "Matrix"):
            file = root / f"HiddenFollowEight{suffix}.lean"
            self.assertEqual(convert(bool(suffix)), file.read_text())

    def test_plates(self):
        for d in (0, 1):
            self.assertEqual(layers(d)[(30+905) % 34] >> 1262 & 1, d)
        x = install("101", "010", 1, "101", "01")
        y = install("101", "011", 1, "101", "01")
        self.assertEqual(x.data[:5*2472], y.data[:5*2472])
        self.assertEqual(x.start, 837-2472*5)
        self.assertEqual(len(x.left), 2472*17*2)
        self.assertEqual(len(x.right), 390)

    def assert_run(self, a, instructions, extra, flips):
        _, states, pins = replay("101", "011", a, instructions, extra=extra, flips=flips)
        want = str(a)
        for i, b in enumerate(instructions+"1"*extra):
            bit = int(b) ^ int(i in flips)
            a = 1-(a & bit)
            want += str(a)
        self.assertEqual(states, want)
        self.assertEqual(pins, instructions+"1"*extra)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_live_operand(self):
        for a, d, u in product((0, 1), repeat=3):
            self.assert_run(a, str(d), 6, [0] if d != u else [])
        self.assert_run(0, "1001110", 7, [])
        self.assert_run(0, "1001110", 7, [2, 5, 8, 12])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_absent(self):
        x = install("101", "010", 0, "011", "10")
        windows = []
        for k, d in enumerate("011"+"10"*3):
            first = (30+905-24-16*(k+2)) % 34
            j = -4107-2472*k-1210
            for n in range(500):
                t = first+34*n
                windows.append((t, j+t, 1, d))
        windows.sort()
        self.assertEqual(sample(x, [w[:3] for w in windows])[1], [w[3] for w in windows])


if __name__ == "__main__":
    unittest.main()
