"""Every-tape comparisons and ordinary Rule 30 timing on a growing cyclic tag program."""
import random
import unittest

from research.compass_bell.crest_climb import compass_bell_crest_climb as a
from research.general.rule30.rule30 import words


class ClimbTest(unittest.TestCase):
    def check_tape(self, w, horizon=4):
        q = 0
        lines = list(a.route(w))
        self.assertEqual(len(lines), 1+(15*len(w)+1).bit_length())
        self.assertTrue(all(1 <= len(line) <= 1+3*len(w) for line in lines))
        for line in lines[:horizon]:
            high = [(i+q) % 14 for i, x in enumerate(w) if x == "1"]
            self.assertEqual(len(line), 1+sum(i % 7 == 3 for i in high))
            self.assertEqual(any(x != y for x, y in line), a.MARK in high)
            if a.MARK in high:
                break
            q = (q+len(w)) % 14
            w = "".join(a.P.rules[i] for i in high)

    def test_literal(self):
        for tape in words(14):
            self.check_tape(tape)
        rng = random.Random(14)
        for n in range(1, 120):
            for _ in range(3):
                tape = "".join("0" if i % 14 == a.MARK else rng.choice("01") for i in range(n))
                self.check_tape(tape, 6)

    def test_records(self):
        self.assertEqual(a.amounts("UUUEDUEDDEEU", 1),
                         [(18, 0), (1, 1), (0, 2), (0, 0)])
        self.assertEqual(a.amounts("UUDD", 1), [])
        for w in words(8):
            lines = list(a.route(a.seed(w)))
            report = next((d for d, line in enumerate(lines)
                           if any(x != y for x, y in line)), None)
            self.assertTrue(all(len(line) == 3 for line in lines[:None if report is None else report+1]))
            difference = abs(w.count("1")-w.count("0"))
            self.assertEqual(report, (difference & -difference).bit_length()-1 if difference else None)

    def test_station(self):
        for w, generation, alarm in [("", None, None), ("1", None, None),
                                     ("0"*10+"1", 0, 701), ("1"+"0"*9, 1, 1101),
                                     ("100", 1, 1501)]:
            r = a.replay(w, 1, "python")
            self.assertEqual((r.generation, r.first), (generation, alarm))
            self.assertEqual(r.patch, 945+6200*r.comparisons+2*len(w))

    def test_late(self):
        for n, alarm, command in [(5, 2301, 234), (6, 3501, 612),
                                  (8, 4701, 1522), (4, None, None)]:
            w = a.seed("1"*n+"0"*(8-n))
            r = a.replay(w, 1, "python")
            self.assertEqual((r.first, r.command), (alarm, command))
            self.assertEqual((r.comparisons, r.patch), (36, 224313))
        with self.assertRaises(ValueError):
            a.replay("", -1)


if __name__ == "__main__":
    unittest.main()
