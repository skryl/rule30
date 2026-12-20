"""Check both outcomes for every conditional transformation in the Quart compiler."""

from itertools import product
from pathlib import Path
import unittest

from research.general.grid_revisit.grid_revisit_switch import (
    IDENTITY,
    certificate,
    conditional,
    switch,
)


def evaluate(jobs, s):
    for a in jobs:
        s = a.table[a.measured(s)]
    return s


class Conditional(unittest.TestCase):
    def test_exhaustive(self):
        sizes = [0] * 4
        for f in product(IDENTITY, repeat=4):
            on, off = conditional(1, f), conditional(0, f)
            sizes[sum(int(a.word) for a in on)] += 1
            for jobs in (on, off):
                self.assertEqual(len(jobs), 4)
                self.assertTrue(all(a.floor == 0 and a.duration == 81810 for a in jobs))
            self.assertEqual([a.table for a in on], [a.table for a in off])
            for s in IDENTITY:
                self.assertEqual(evaluate(on, s), f[s])
                self.assertEqual(evaluate(off, s), s)
        self.assertEqual(sizes, [1, 78, 167, 10])

    def test_kernel_witness(self):
        root = Path(__file__).resolve().parents[3]
        lean = (root / "Rule30/GridRevisitQuartSwitch.lean").read_text()
        self.assertIn("private def catalog : Nat := " + hex(certificate()) + "\n", lean)

    def test_composed_transformations(self):
        pair = ((2, 3, 0, 1), (0, 1, 3, 2))
        for b in range(2):
            jobs = switch(b, *pair)
            self.assertEqual(sum(a.duration for a in jobs), 654480)
            for s in IDENTITY:
                self.assertEqual(evaluate(jobs, s), pair[b][s])


if __name__ == "__main__":
    unittest.main()
