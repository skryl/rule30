"""Raw-bit routing and two ordinary detectors for aligned tables."""
import random
import unittest

from research.compass_bell.crest_aligned import compass_bell_crest_aligned as a
from research.general.rule30.rule30 import Program, words


class AlignedTest(unittest.TestCase):
    def test_diagram(self):
        rng = random.Random(9151)
        for n in range(1, 7):
            for _ in range(16):
                mark = rng.randrange(n)
                sizes = [rng.randrange(2)*n if i != mark else rng.randrange(n+2)
                         for i in range(n)]
                p = Program(tuple("".join(rng.choice("01") for _ in range(k)) for k in sizes))
                for w in words(4):
                    d = a.diagram(p, mark, w)
                    self.assertEqual(len(d), len(w)*n)
                    self.assertTrue(all(x == "0" or x == w[i % len(w)] for i, x in enumerate(d)))
                    _, depth, _ = a.source(p, mark, w)
                    first = None if "1" not in d else d.index("1")//len(w)
                    self.assertEqual(first, depth)

    def test_late_mark(self):
        p, mark, yes, no = a.chain(3)
        r = a.replay(p, mark, yes, "python")
        self.assertEqual((r.command, r.generation, r.sign, r.alarm), (89, 3, 4587, 4616))
        self.assertEqual(r.patch, 4647+1606*3*len(yes)*(len(p.rules)+1))
        s = a.replay(p, mark, no, "python")
        self.assertEqual((s.command, s.sign, s.alarm, s.peak), (None, None, None, 80))

    def test_ordinary_ticks(self):
        for p, mark in ((Program(("0",)), 0),
                        (Program(("10", "1")), 1),
                        (Program(("0001", "", "01", "0011")), 2)):
            for w in words(2):
                a.replay(p, mark, w, "python")

    def test_invalid(self):
        p = Program(("1", "11"))
        with self.assertRaises(ValueError):
            a.replay(p, 1, "")
        with self.assertRaises(ValueError):
            a.replay(p, 2, "1")
        with self.assertRaises(ValueError):
            a.replay(p, 0, "02")


if __name__ == "__main__":
    unittest.main()
