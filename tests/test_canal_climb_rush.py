from itertools import product
from pathlib import Path
import unittest

from research.canal.climb_choice.canal_climb_choice import stock
from research.canal.climb_rush.canal_climb_rush import DELAYS, OFFSETS, board, certificate, replay


class TestRush(unittest.TestCase):
    def test_tables(self):
        for i, s in enumerate(OFFSETS[:3]):
            path = Path(__file__).resolve().parents[1] / "Rule30" / f"CanalClimbRush{s}.lean"
            self.assertEqual(certificate(i), path.read_text())

    def test_every_flag(self):
        for n in (1, 3, 11):
            for v in product("01", repeat=4):
                bits = "".join(v)
                row = board(n, bits)
                changed = int(row.data[::-1], 2) ^ stock(n+1)
                mask = sum(int(b) << (139*n+s-1) for s, b in zip(OFFSETS, bits))
                self.assertEqual(changed, mask)
                expected = (None, None)
                if "1" in bits:
                    t = 403*n+DELAYS[bits.index("1")]
                    expected = t+1, t+14
                self.assertEqual(replay(n, bits)[1:], expected)
                if n == 1:
                    self.assertEqual(replay(n, bits, "python")[1:], expected)

    def test_bad_arguments(self):
        for n, v in ((0, "1111"), (1, "111"), (3, "1112"), (2, "11111")):
            with self.assertRaises(ValueError):
                board(n, v)
