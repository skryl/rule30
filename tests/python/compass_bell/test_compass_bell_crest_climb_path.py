"""Individual direct paths, verified independently from padded cyclic tag scans."""
import random
import unittest

from research.compass_bell.crest_climb_path import compass_bell_crest_climb_path as p
from research.general.rule30.rule30 import words


class PathTest(unittest.TestCase):
    def test_all_phases(self):
        rng = random.Random(14)
        for w in words(11):
            r = p.registers(w)
            age = 0
            for d, line in enumerate(p.climb.route(w, 8)):
                self.assertEqual(r.age(age), d)
                age += len(line)
            for d in (0, 1, 2):
                q, slots = p.climb.padded.frame(p.climb.P, w, d)
                self.assertEqual(q, r.phase(d))
                for i in (0, len(slots), rng.randrange(len(slots))):
                    self.assertEqual(p.slot(w, r, d, i), slots[i] if i < len(slots) else "-")
            if len(w) % 7:
                self.assertEqual(p.slot(w, r, 7, 0), "-")

    def test_aligned(self):
        rng = random.Random(21)
        for n in (7, 14, 21, 28, 35, 42):
            for _ in range(4):
                w = "".join(rng.choice("01") for _ in range(n))
                r = p.registers(w)
                for d in (2, 3):
                    q, slots = p.climb.padded.frame(p.climb.P, w, d)
                    self.assertEqual(q, r.phase(d))
                    for i, bit in enumerate(slots):
                        if bit != "-" or i % 3331 == 0:
                            self.assertEqual(p.slot(w, r, d, i), bit)

    def test_deep(self):
        d = 1000
        for root, digit in [(7, 0), (8, 1), (3, 3)]:
            w = "".join(str(int(j in (root, digit))) for j in range(14))
            i = root*21**d+digit*(21**d-1)//20
            self.assertEqual(p.slot(w, p.registers(w), d, i), "1")
        with self.assertRaises(ValueError):
            p.slot("", p.registers(""), -1, 0)

    def test_window(self):
        self.assertEqual(p.replay(p.climb.seed("11111100"), 1, 66, "python"), (1, 0, "1"))
        self.assertEqual(p.replay("1", 2, 0, "python"), (2, 1, "0"))
        self.assertEqual(p.replay("", 2, 0, "python"), (2, 0, "-"))
        with self.assertRaises(ValueError):
            p.replay("00000000001", 1, 0, "python")


if __name__ == "__main__":
    unittest.main()
