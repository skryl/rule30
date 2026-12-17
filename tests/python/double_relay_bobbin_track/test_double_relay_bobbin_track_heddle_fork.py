import unittest
from collections import Counter
from itertools import product

from research.double_relay_bobbin_track.heddle_fork.double_relay_bobbin_track_heddle_fork import (
    SITES, TURNS, board, check, film, program, steer,
)
from research.double_relay_bobbin_track.heddle_ripple.double_relay_bobbin_track_heddle_ripple import replay


class ForkTests(unittest.TestCase):
    def test_six_independent_sites(self):
        ref = board("000000", "011", "01")
        for index, site in enumerate(SITES):
            v = "".join(str(int(i == index)) for i in range(6))
            x = board(v, "011", "01")
            self.assertEqual([j for j in range(-20, 2820) if ref[j] != x[j]], [site])

    def test_switch_table(self):
        results = Counter()
        commands = 0
        for digits in map("".join, product("01", repeat=6)):
            out, edits = check(digits, "10", "0110100")
            results[out.trace.reports[:1]] += 1
            commands += len(edits)
        self.assertEqual(results, {(1386,): 32, (2112,): 8, (2552,): 2, (): 22})
        self.assertEqual(commands, 84)

    def test_both_real_controls(self):
        row = board("010100")
        raw, changes = check("010100")
        self.assertEqual(replay(row, 2880), raw.trace)
        for n in TURNS[:2]:
            self.assertEqual(raw.pins(n), "11")
            self.assertEqual(changes[n, "11"], (2552,))
            self.assertFalse(changes[n, "01"])
            self.assertEqual(changes[n, "00"], (11*(n+3),))
            self.assertEqual(changes[n, "10"], (11*(n+3),))
            self.assertEqual(steer(n, "01"), {(11*n - 3, 31): 0})
            self.assertEqual(steer(n, "10"), {(11*n - 2, 22): 0})

    def test_suppression(self):
        for tail in ("00", "01", "10", "11"):
            raw, changes = check("0110" + tail)
            self.assertEqual(raw.pins(TURNS[1]), "01")
            self.assertFalse(raw.trace.reports)
            self.assertEqual(changes[TURNS[0], "10"], (1386,))

    def test_reject(self):
        with self.assertRaises(ValueError):
            program("1000")
        with self.assertRaises(ValueError):
            board("0111111")
        with self.assertRaises(ValueError):
            steer(0, "11")
        with self.assertRaises(ValueError):
            film(board("010101"), edits={(0, 17): 0})


if __name__ == "__main__":
    unittest.main()
