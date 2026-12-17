"""Independent replay of the finite examples in research/project/proof_plan/README.md."""
from itertools import product
import unittest

from research.general.rule30.rule30 import Program, Row


class ProofPlanTests(unittest.TestCase):
    def test_held_boundary_is_sharp(self):
        # Site 0 is the final one of the left checkerboard. Eleven free
        # neighbors suffice to evaluate sites 1 and 2 through tick 9.
        late = 0
        for bits in product("01", repeat=11):
            row = Row("1" + "".join(bits), 0, left="01")
            samples = list(row.cone(1, 2, 9))
            late += samples[8] != (0, 1)
            self.assertEqual(samples[9], (0, 1))
        self.assertEqual(late, 112)  # 56 choices of the first 10 bits, either last bit

    def test_marked_instruction(self):
        pilot = Program(("10", "01", ""))
        for word, expected in [
            ("100", (0, "10", False)),
            ("010", (0, "01", False)),
            ("110", (0, "1001", False)),
            ("001", (0, "", True)),
            ("000", (0, "", False)),
            ("11", (2, "1001", False)),
        ]:
            *before, (q, tape) = pilot.states(word, len(word))
            hit = any(i == 2 and x.startswith("1") for i, x in before)
            self.assertEqual((q, tape, hit), expected)

    def test_growth(self):
        growth = Program(("1010", ""))
        word = "10"
        for _ in range(7):
            *before, (q, tape) = growth.states(word, len(word))
            self.assertFalse(any(i == 1 and x.startswith("1") for i, x in before))
            self.assertEqual((q, tape), (0, word + word))
            word = tape

    def test_failed_candidate(self):
        def trial(word):
            data = "100" + "".join("1" + b for b in word) + "00"
            row = Row(data, left="0100", right="1001")
            return ["".join(map(str, cells))
                    for cells in row.cone(0, 4 + 4*len(word), 4*len(word) + 2)]

        for word, expected in [("0", "110010100"), ("1", "110111000")]:
            rows = trial(word)
            self.assertEqual(rows[6], expected)
            self.assertFalse(any(x.startswith("000") for x in rows))
        self.assertEqual(next(t for t, x in enumerate(trial("10")) if x.startswith("000")), 4)
