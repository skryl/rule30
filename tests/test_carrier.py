"""Check the search with ordinary Rule 30 light cones."""
from itertools import product
import json
from pathlib import Path
import unittest

from research.general.carrier.carrier import BACKGROUND, INPUTS, discover, gate, ring
from research.general.rule30.rule30 import Row


class CarrierTests(unittest.TestCase):
    def test_search(self):
        result = json.loads((Path(__file__).resolve().parents[1] / "results/carrier.json").read_text())
        self.assertEqual(result, discover())
        self.assertEqual(result["background"], BACKGROUND)
        self.assertEqual((result["and_tick"], result["nand_tick"]), (4, 7))
        self.assertEqual((result["period"], result["repeat"]), (4, [9, 13]))

    def test_rings(self):
        for p in range(1, 5):
            for previous in range(1 << p):
                traces = ring(p, previous)
                if not traces:
                    continue
                w = "".join(str(x & 1) for x in traces)
                x = Row("", 0, w[::-1], w)
                for t, row in enumerate(x.cone(-p, len(w)-1, p)):
                    expect = tuple((c >> (t % p)) & 1 for c in traces)
                    self.assertEqual(row[p-t:p-t+len(w)], expect)
        with self.assertRaises(ValueError):
            ring(3, 8)

    def test_gates(self):
        for (a, b), tail in product(INPUTS, ("0", "1", "0100011", BACKGROUND)):
            for t, row in enumerate(gate(a, b, tail).cone(-100, 8, 100)):
                if t % 4 == 0:
                    self.assertEqual(row[101-t], a)
                if t == 4:
                    self.assertEqual(row[104], a & b)
                if t >= 7 and (t-7) % 4 == 0:
                    self.assertEqual(row[108-t], 1-(a & b))
