import unittest
from itertools import product
from pathlib import Path

from research.forward_loom.balance.forward_loom_balance import guard, record, replay, score


class BalanceTest(unittest.TestCase):
    def test_guard(self):
        root = Path(__file__).resolve().parents[3]
        self.assertIn(hex(guard()), (root / "Rule30/ForwardLoomBalanceCheck.lean").read_text())

    def test_early_equal_late(self):
        self.assertEqual(replay("", 1, 0)[-1], [3887])
        self.assertEqual(replay("", 0, 0), (1165, 1085, 0, []))
        self.assertEqual(replay("", 0, 0, flip=True), (1165, 1085, 1, [2309]))
        self.assertEqual(replay("1", 0, 1), (25897, 81248, 1, [82472]))

    def test_literal_updates(self):
        for n in range(10):
            for xs in product("UD", repeat=n):
                z = 0
                for letter in xs:
                    z = z - 1 if letter == "U" else -1 - z
                script = record(xs)
                self.assertEqual((len(script), script.count("-")), (5*n + 1, n))
                for b in (False, True):
                    self.assertEqual(score(script, b) != 2*n, (z != 0) or b)
