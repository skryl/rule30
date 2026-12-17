"""Verify the generated symbols and the causal matrix for all six one-cell tests."""

import unittest

from research.bobbin.echo.bobbin_echo import (
    BAND, COMMANDS, DATES, LAGS, OFFSETS, RANKS, T, check_queue, normal, trial,
)
from research.bobbin.pin.bobbin_pin import APPEND, Queue, launch, walk


class Echo(unittest.TestCase):
    def test_birth_and_head(self):
        check_queue()
        for origin, within, born, read in ((0, 0, 0, 2), (1, 2, 1, 3), (10, 0, 4, 5)):
            _, q = launch(1, 1, origin)
            self.assertEqual(q.bits[0], "1")
            self.assertEqual(APPEND[q.phase][within], "1")
            self.assertEqual(OFFSETS[born], len(q.bits) - 1 + within)
            self.assertEqual(COMMANDS[born], origin + 1)
            self.assertEqual(COMMANDS[read], COMMANDS[born] + OFFSETS[born])
            self.assertEqual(RANKS[born], RANKS[read])
            self.assertLess(DATES[born], DATES[read])

    def test_two_pending(self):
        self.assertEqual(launch(1, 1, 2)[1].bits, "01000000100")
        for a, b, stop in ((0, 0, 13), (0, 1, 19), (1, 0, 14)):
            q = Queue(2, f"0{a}000000{b}00")
            for _ in range(2, stop):
                self.assertTrue(q.bits)
                q = q.step()
            self.assertFalse(q.bits)

    def test_markers(self):
        for r, d in ((4, 0), (11, 13), (15, 21)):
            prefix = BAND >> (21 - d)
            self.assertEqual(walk(prefix, 256 << r), prefix ^ 1)

    def test_influence(self):
        u = normal()
        self.assertEqual(u.bits, (1, 1, 1, 1, 0, 0))
        self.assertIsNone(u.first)
        for j in range(6):
            v = trial(j)
            self.assertEqual(v.first, T + LAGS[j])
            self.assertEqual(v.bits[:j], u.bits[:j])
            for k in range(j, 6):
                self.assertEqual(v.bits[k] != u.bits[k], (j, k) != (1, 2))


if __name__ == "__main__":
    unittest.main()
