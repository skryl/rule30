import re
import unittest
from itertools import product
from pathlib import Path

from research.copper_guard.reed.copper_guard_reed import masks, replay, triple
from research.general.orbits.orbits import sample


class ReedTests(unittest.TestCase):
    def test_masks(self):
        path = Path(__file__).resolve().parents[1] / "Rule30" / "CopperGuardReed.lean"
        for active in (False, True):
            keys = re.findall(r"\| " + str(active).lower() + r", (\d+) => (0x[0-9a-f]+)",
                              path.read_text())
            self.assertEqual([(int(k), int(v, 16)) for k, v in keys],
                             list(enumerate(masks(active))))

    def test_three_bits(self):
        for bits in product((0, 1), repeat=3):
            for right in ("0", "1", "01101"):
                row = triple(*bits, right=right)
                _, words, _, _ = replay(row, 22)
                expected = tuple(8*x for x in bits)
                if any(bits):
                    expected = expected[:bits.index(1)+1]
                self.assertEqual(words, expected)

    def test_positive_veto(self):
        for k in range(3):
            row = triple(*(int(i == k) for i in range(3)))
            due = 171+11*k
            self.assertEqual(replay(row, due+1)[2:], (11*k, due))
            _, frame = sample(row, [(11*k+8, row.start+3, 1), (due, 2, 1)],
                              flip=(11*k, row.start+7))
            self.assertEqual(frame, ["1", "1"])

    def test_late_alias(self):
        row = triple(0, 0, 0)
        self.assertEqual(replay(row, 458)[2:], (286, 457))
        self.assertEqual(replay(row, 458)[1:], replay(row, 458, "python")[1:])
        self.assertEqual(replay(triple(0, 0, 1, 1), 480)[2:], (22, 479))
