"""Cross-check the four-residue path at every live depth tested."""
import unittest

from research.compass_bell.crest_drift import compass_bell_crest_drift as a
from research.general.rule30.rule30 import Program, words


class DriftTest(unittest.TestCase):
    def test_paths(self):
        for p in (Program(("1",)), a.pilot.PILOT, Program(("10", "01101001", "")),
                  Program(("101000", "11", "101000", "")), a.uniform.EXAMPLE):
            mark = len(p.rules)-1
            for w in words(4):
                _, first = a.uniform.source(p, mark, w, 3)
                for d in range(1+(2 if first is None else min(first, 2))):
                    self.assertEqual(a.project(p, mark, w, d), a.padded.frame(p, w, d))

    def test_physical(self):
        frame = a.replay(a.pilot.PILOT, 2, "10", 1, "python", trial=True)
        self.assertEqual(frame, (2, "10--"))
        growing = a.replay(a.uniform.EXAMPLE, 3, "10", 1, "python")
        self.assertEqual(growing, (2, "101000--------------"))

    def test_errors(self):
        with self.assertRaises(ValueError):
            a.project(a.pilot.PILOT, 2, "0", -1)
        with self.assertRaises(ValueError):
            a.replay(a.uniform.EXAMPLE, 3, "", 0, trial=True)


if __name__ == "__main__":
    unittest.main()
