"""Check all 234 commands on live pairs and both transfer directions."""
from itertools import product
from pathlib import Path
import re
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.two.nine.two_nine import codes, evaluate, execute, replay
from research.two.nine_pair.two_nine_pair import LABELS, OPERATIONS, WORDS, keys, step


def label(x, y):
    return LABELS[x+3*y]


class Pair(unittest.TestCase):
    def test_all_pairs(self):
        self.assertEqual(sorted(LABELS), list(range(9)))
        for op, b, x, y in product(OPERATIONS, range(2), range(3), range(3)):
            a = keys(op, b)
            dest = label(*step(op, b, x, y))
            self.assertEqual(len(codes(a)), 43)
            self.assertEqual(evaluate(a, label(x, y)), dest)
            self.assertEqual(execute(a, label(x, y), upper=0x107f8c), dest)

    def test_lean_certificate(self):
        src = Path(__file__).resolve().parents[3]/"Rule30"/"TwoNineArithmetic.lean"
        values = [int(s, 16) for s in re.findall("0x[0-9a-f]+", src.read_text())]
        self.assertEqual(values, [int("1"+w[::-1], 4) for pair in WORDS.values() for w in pair])

    def test_ternary_sum(self):
        for x, y, c in product(range(3), range(3), range(2)):
            w = keys("carryOne" if c else "carry")
            self.assertEqual(LABELS.index(execute(w, label(x, y))), x+y+c)

    def test_errors(self):
        for op, b in (("missing", False), ("idle", 2)):
            with self.assertRaises(ValueError):
                keys(op, b)
        with self.assertRaises(ValueError):
            step("inc", False, 0, 3)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_move(self):
        for x, y, b in product(range(3), range(3), range(2)):
            start = label(y, x) if b else label(x, y)
            out = replay([keys("move", b)]*3, start, left="01", right="101")
            for n, actual in enumerate(out):
                pair = (max(0, x-n), (y+min(x, n)) % 3)
                self.assertEqual(actual, label(*(pair[::-1] if b else pair)))

    def test_fresh_controls(self):
        # A decrement that consumes the last unit enables a different
        # branch on the next instruction. Both instructions see one row.
        w = [keys("dec"), keys("branch"), keys("move", True), keys("carryOne")]
        for x, y in product(range(3), repeat=2):
            a = max(0, x-1)
            b, c = max(0, a-1), (y+(a == 0)) % 3
            d, e = (b+(c > 0)) % 3, max(0, c-1)
            self.assertEqual(replay(w, label(x, y)), [
                label(x, y), label(a, y), label(b, c), label(d, e), LABELS[d+e+1]])


if __name__ == "__main__":
    unittest.main()
