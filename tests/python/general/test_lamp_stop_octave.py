"""Independent timing, launch, compiler and open-boundary checks."""

from itertools import product
from random import Random
import unittest

from research import REPO_ROOT
from research.general.lamp_stop import octave, octave_compiler, octave_feedback
from research.hidden_tile.follow.hidden_tile_follow_phase import effective


def result(code, i):
    for op in code:
        i = octave.action(op, i)
    return i


class Octave(unittest.TestCase):
    def test_schedule(self):
        expected = {
            "idle": "01234567", "s01": "10234567", "s12": "02134567",
            "s23": "01324567", "s34": "01243567", "r345": "01253467",
            "s56": "01234657", "s67": "01234576", "merge": "01233567",
        }
        for op, parts in octave.OPS.items():
            lane = "a"
            for k in parts:
                src, dst, *_ = octave.PARTS[k]
                self.assertEqual(src, lane)
                lane = dst
            self.assertEqual(lane, "a")
            self.assertEqual(sum(map(octave.cost, parts)), 3552)
            self.assertEqual(1194*len(parts)-3552, 1224)
            self.assertEqual("".join(str(octave.action(op, i)) for i in range(8)), expected[op])
        self.assertEqual(octave.PARTS["probe"][2], "01000000")

    def test_caps(self):
        for i, arrival in enumerate(octave.LANE["a"]):
            word = octave.cap(i)
            self.assertLess(word, 1 << 305)
            for t in range(4, arrival):
                self.assertEqual(effective(word), octave.pair(t))
                word = octave.tick(word)
            n, token = octave.CODE[octave.STATE[arrival % 34]]
            self.assertEqual(word % (1 << n), token)
            self.assertNotEqual(effective(word), octave.pair(arrival))

    def test_tables(self):
        swaps, merges = octave_compiler.library()
        for i, j, k in product(range(8), repeat=3):
            self.assertEqual(result(swaps[i, j], k), j if k == i else i if k == j else k)
            self.assertEqual(result(merges[i, j], k), j if k == i else k)
        self.assertEqual(octave_compiler.lean(),
                         (REPO_ROOT / "Rule30" / "LampStopOctaveTable.lean").read_text())

    def test_maps(self):
        rng = Random(1194)
        tests = [tuple(range(8)), tuple(reversed(range(8))), (7,)*8, (6, 0, 6, 3, 0, 6, 3, 2)]
        tests += [tuple(rng.randrange(8) for _ in range(8)) for _ in range(256)]
        for table in tests:
            for padded in (True, False):
                code = octave_compiler.program(table, padded=padded)
                self.assertEqual(tuple(result(code, i) for i in range(8)), table)
                if padded:
                    self.assertEqual(len(code), 120)

    def test_outputs(self):
        self.assertEqual(len(octave_feedback.PULSE), 8)
        self.assertEqual(len(octave_feedback.BANK), 64)
        for i in range(8):
            self.assertEqual(result(octave_feedback.PULSE, i), (i-1) % 8)
            self.assertEqual(result(octave_feedback.BANK, i), i)
            self.assertEqual(result(octave_feedback.BANK[8*i+1:], 1), (i+1) % 8)
        self.assertEqual(list(octave_feedback.points(0))[-1], (198975, -68548, 1))

    def test_open_endings(self):
        self.assertEqual(octave.lean(),
                         (REPO_ROOT / "Rule30" / "LampStopOctaveCheck.lean").read_text())


if __name__ == "__main__":
    unittest.main()
