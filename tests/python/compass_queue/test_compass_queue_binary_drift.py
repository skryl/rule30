"""Reconstruct the command addresses on the unmodified Chime row."""
import unittest

from research.general.orbits.orbits import sample
from research.watch_head_canal.overview.watch_head_canal import lay
from research.watch_head_canal.chime.watch_head_canal_chime import POSITIVE, FLAG
from research.watch_head_canal.needle.watch_head_canal_needle import age


class DriftTests(unittest.TestCase):
    def test_command_addresses(self):
        row = lay(0, POSITIVE)
        # Locate changes in the moving frame directly from full light cones.
        times = [0] + [2 << r for r in range(1, 6)]
        base, *later = sample(row, [(t, t+1, 41) for t in times])[1]
        taps = [max(i for i, (a, b) in enumerate(zip(base, word), 1) if a != b)
                for word in later]
        self.assertEqual(taps, [33, 31, 30, 28, 25])
        expected = [
            (0, [33], "1"), (170, [201, 200, 198, 195], "0110"),
            (182, [212, 210, 207], "110"), (190, [218, 215], "10"),
            (206, [231], "1"),
        ]
        tape = "1"
        for k, (t, sites, raw) in enumerate(expected):
            self.assertEqual(t, 2*(age(k, tape)-age(0, "1")))
            self.assertEqual([t+i for i in taps[k:k+len(tape)]], sites)
            cells = sample(row, [(t, j, 1) for j in sites])[1]
            self.assertEqual("".join(cells), raw)
            tape = tape[1:] + (FLAG if k % 4 == 0 and tape[0] == "1" else "")
        self.assertEqual(tape, "")
        self.assertEqual(2*(age(5, tape)-age(0, "1")), 302)
