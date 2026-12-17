"""Check the single-root lookup against direct gap-aware passes."""
import random
import unittest

from research.compass_bell.crest_projection import compass_bell_crest_projection as a
from research.general.rule30.rule30 import Program, words


class ProjectionTest(unittest.TestCase):
    def test_live_frames(self):
        rng = random.Random(331)
        for n in (1, 2, 3, 4):
            for _ in range(6):
                mark = rng.randrange(n)
                sizes = [rng.randrange(2)*n if i != mark else rng.randrange(n+1)
                         for i in range(n)]
                p = Program(tuple("".join(rng.choice("01") for _ in range(k)) for k in sizes))
                for w in words(3):
                    _, hit, _ = a.padded.aligned.source(p, mark, w)
                    for d in range(1+(3 if hit is None else min(hit, 3))):
                        self.assertEqual(a.project(p, w, d), a.padded.frame(p, w, d))

    def test_one_origin(self):
        p = Program(("011", "101", ""))
        d = 3
        for i in range(27, 54):
            self.assertEqual(a.cell(p, "010", d, i), a.cell(p, "111", d, i))

    def test_physical(self):
        self.assertEqual(a.replay(Program(("01", "1")), 1, "10", 1, "python"), (0, "01--"))
        self.assertEqual(a.replay(Program(("10", "1")), 1, "10", 2, "python"),
                         (0, "10------"))
        self.assertEqual(a.replay(Program(("1",)), 0, "", 1, "python"), (0, "--"))


if __name__ == "__main__":
    unittest.main()
