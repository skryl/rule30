import re
import unittest
from pathlib import Path

from research.flare.lookout.flare_lookout import STATES, board, choose, diagnostic, direct, masks, motion, replay
from research.general.orbits.orbits import sample


class Lookout(unittest.TestCase):
    def test_contact(self):
        self.assertEqual(replay(14, 1)[1:], ([14], 11, (215, 216)))
        self.assertEqual(replay(6, 21)[2:], (231, (435, 436)))
        self.assertEqual(replay(6, 20)[2:], (None, (None, None)))
        self.assertEqual(replay(0x6491f1526, 180)[2:], (1859, (2063, 2064)))

    def test_open_boundary(self):
        for r in ("0", "1", "00101"):
            for s in STATES:
                for y in range(8):
                    replay(16*y+s, 5, right=r)

    def test_scalar(self):
        self.assertEqual(replay(30, 3)[1:], replay(30, 3, "python")[1:])

    def test_required_prefix(self):
        for i in range(16):
            if i not in STATES:
                with self.assertRaises(ValueError):
                    board(i)

    def test_logic(self):
        for s in STATES:
            for i in range(8):
                t = replay(s+(i << 4), 1)[2]
                self.assertEqual(t == 11, choose(s, i))

    def test_masks(self):
        directory = Path(__file__).resolve().parents[3]
        source = (directory/"Rule30"/"FlareLookoutRoute.lean").read_text()
        numbers = re.findall(r"\| (?:false|true), \d+ => (0x[0-9a-f]+)", source)
        self.assertEqual([int(x, 16) for x in numbers], masks(False)+masks(True))

    def test_diagnostic(self):
        self.assertEqual(diagnostic(14, 1), ((0, 109), 435, 436))
        self.assertEqual(diagnostic(22, 1), ((0, 111), 435, 436))
        self.assertEqual(diagnostic(0x6491f1526, 170), ((1848, 111), 2129, 2130))

    def test_motion(self):
        self.assertEqual(motion()[-3:], [164, 64, 0])
        row = board(0x12236d15e38a)
        _, (a, b) = sample(row, [(0, 107, 39), (11, 107, 39)], "auto")
        self.assertEqual(a[:38], b[:38])
        self.assertNotEqual(a[-1], b[-1])

    def test_earliest(self):
        for word, end in ((14, 5), (6, 225), (0x6491f1526, 1853)):
            self.assertIsNone(direct(word, end-1))
            self.assertEqual(direct(word, end), end)

    def test_at_every_tick(self):
        for right in ("0", "001011"):
            for s in STATES:
                for d in range(8):
                    v = s + 16*d
                    hit = replay(v, 6, right=right)[2]
                    self.assertEqual(direct(v, 60, right=right),
                                     None if hit is None else hit-6)

    def test_latch(self):
        directory = Path(__file__).resolve().parents[3]
        source = (directory/"Rule30"/"FlareLookoutPin.lean").read_text()
        values = [int(s, 16) for s in re.findall(r"\| \d+ => (0x[0-9a-f]+)", source)]
        self.assertEqual(values, masks(False, 12))
        for i in range(4096):
            if (values[-1] >> i) & 1:
                self.assertEqual(choose((i >> 4) % 16, i >> 8), not bool(i & 128))
        row = board(0x6491f1526)
        _, reads = sample(row, [(11*k, 110, 1) for k in range(1, 169)], "auto")
        self.assertEqual("".join(reads), "1"*167+"0")
