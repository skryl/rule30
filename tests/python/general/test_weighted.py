import itertools
from pathlib import Path
import unittest

from research.general.packets.relay import expand, packed
from research.general.weighted import weighted as w


def words(alphabet, size):
    for n in range(size+1):
        yield from map("".join, itertools.product(alphabet, repeat=n))


def height(s):
    return s.count("+") - s.count("-")


class WeightedTest(unittest.TestCase):
    def test_packets(self):
        for program in words(w.OPS, 2):
            for q in range(3):
                for tail in ("0", "1", "10110"):
                    self.assertEqual(w.read(program, q, tail), w.reference(program, q))
        source = (Path(__file__).resolve().parents[3]/"Rule30/Weighted.lean").read_text()
        for k in "PN":
            self.assertIn(hex(packed(expand(w.OPS[k][0]))), source)
        for c in "+-.":
            for q in range(3):
                self.assertEqual(w.reference(w.signs(c), q), (q, height(c) if q == 1 else 0))

    def test_signed_product(self):
        for a, b in itertools.product(words("+-.", 2), repeat=2):
            p = w.product(a, b)
            self.assertEqual(len(p), len(a)*(4*len(b)+6))
            self.assertEqual(w.reference(p), (1, height(a)*height(b)))
        for a, b in [("++", "-."), ("-", "--"), ("-.", "+-"), ("+-", "--")]:
            self.assertEqual(w.read(w.product(a, b), 1, "101"), (1, height(a)*height(b)))

    def test_balance(self):
        for s in words("+-.", 3):
            self.assertEqual(w.read(w.signs(s)), (1, height(s)))
            self.assertEqual(w.probes(s, "01101") == "00", height(s) == 0)
            self.assertEqual(w.square(s, "10011") == "0", height(s) == 0)
        for s in ["++--", "+-++", "++++", "----", "..+-"]:
            self.assertEqual(w.probes(s) == "00", height(s) == 0)
            self.assertEqual(w.square(s) == "0", height(s) == 0)

    def test_raw_sites(self):
        row = w.encoded("P", 118, 2)
        actual = list(w.samples(row, [(tick, 10, 13) for tick in range(229)]))
        self.assertEqual(actual, ["".join(map(str, line)) for line in row.cone(10, 22, 228)])

    def test_terminal_gate(self):
        for word in words(w.OPS, 2):
            for q in range(3):
                state, total = w.reference(word, q)
                tick = 216*len(word) + 12*total + 24
                expected = dict(tick=tick, site=tick, nand=int(not(total%2 and state == 2)),
                                parity=total%2)
                for right, left in (("0", "0"), ("1", "10100")):
                    self.assertEqual(w.phase(word, q, right, left), expected)
        self.assertEqual([w.phase(p)["nand"] for p in ("AAA", "AAB", "NAA", "NAB")],
                         [1, 1, 1, 0])
