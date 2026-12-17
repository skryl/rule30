"""Two generated sweeps, their causal edit, and its sharp endpoint."""
import unittest

from research.double_relay_bobbin_track.heddle_harvest.double_relay_bobbin_track_heddle_harvest import (
    RULES, SITES, board, check, hear, receive, trace,
)
from research.double_relay_bobbin_track.heddle_pace.double_relay_bobbin_track_heddle_pace import signals
from research.general.rule30.rule30 import Program


CASES = {
    "00": ("010010", "01010"),
    "01": ("01010", "010010"),
    "10": ("10010", "10010"),
    "11": ("1010", "1010"),
}


class Harvest(unittest.TestCase):
    def test_independent_inputs_and_actual_descendants(self):
        for east, right in (("", "0"), ("", "1"), ("10101", "010110")):
            plain = board("00", east, right)
            self.assertEqual("".join(str(plain[j]) for j in range(172, 172+len(east))), east)
            for word, expected in CASES.items():
                seed = board(word, east, right)
                self.assertEqual([j for j in range(-180, 360) if seed[j] != plain[j]],
                                 [j for j, b in zip(SITES, word) if b == "1"])
                records = check(word, east, right, ticks=605)
                self.assertEqual(tuple(w for _, _, w in records), expected)
                path = list(Program(RULES).states(
                    "".join(b + str(1-int(b)) for b in word), 15))
                self.assertEqual(path[4][1], expected[0])
                self.assertEqual(path[4+len(expected[0])][1], expected[1])

    def test_single_site_control_and_following_sweeps(self):
        for right in ("0", "1", "010011"):
            x = board("00", right=right)
            raw = list(trace(x))
            edit = list(trace(x, erase=True))
            self.assertEqual(raw[:34], edit[:34])
            self.assertEqual([j-1 for j, (p, q) in enumerate(zip(raw[34], edit[34]))
                              if p != q], [5])
            self.assertEqual(raw[34][6] + edit[34][6], "10")
            self.assertEqual([raw[t][6] for t in (45, 56, 67, 78)], list("0010"))
            self.assertEqual([edit[t][6] for t in (45, 56, 67, 78)], list("0010"))
            self.assertEqual(raw[89][6] + edit[89][6], "01")
            self.assertNotIn(91, signals("".join(w[4] for w in raw)))
            self.assertIn(91, signals("".join(w[4] for w in edit)))
            self.assertEqual(receive(raw)[1][1], 133)
            self.assertEqual(receive(edit)[1][1], 100)
            self.assertEqual(check("00", right=right, erase=True, ticks=660),
                             [(6, 78, "000010")] + [(8+2*j, 100+22*j, "10")
                                                     for j in range(4)])

    def test_scalar_cone_and_exact_limit(self):
        x = board("00")
        rows = list(trace(x, 177))
        actual = ["".join(map(str, w)) for w in x.cone(-1, 25, 177)]
        self.assertEqual(rows, actual)
        # Apply the same one-cell edit in a full scalar light cone.
        area = list(next(w for j, w in enumerate(x.cone(-144, 168, 34)) if j == 34))
        area[144+5] = 0
        edit = list(trace(x, 177, erase=True))
        for t in range(34, 178):
            pad = 177-t
            self.assertEqual("".join(map(str, area[pad:pad+27])), edit[t])
            area = [a ^ (b | c) for a, b, c in zip(area, area[1:], area[2:])]
        self.assertEqual(list(hear(edit))[-1], (177, "0"))
        self.assertEqual(list(Program(RULES).states("10", 8))[-1], (0, "10"))

    def test_reject_invalid_and_truncated(self):
        with self.assertRaises(ValueError):
            board("101")
        with self.assertRaises(ValueError):
            check("01", erase=True)
        with self.assertRaises(ValueError):
            receive(trace(board("00"), ticks=132))
        with self.assertRaises(ValueError):
            list(trace(board("00"), ticks=33, erase=True))


if __name__ == "__main__":
    unittest.main()
