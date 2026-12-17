import unittest
from pathlib import Path

from research.forward_loom.chorus import forward_loom_chorus as chorus
from research.general.orbits.orbits import EXE


class ChorusTest(unittest.TestCase):
    def test_masks(self):
        masks, triples = chorus.certificates()
        source = Path(__file__).resolve().parents[3]/"Rule30"/"ForwardLoomChorusTable.lean"
        text = source.read_text()
        for mask in masks:
            self.assertIn(hex(mask), text)
        self.assertEqual(triples, (3, 5, 5, 4, 7, 0, 5, 5, 5, 4, 6))
        self.assertEqual(chorus.windows(3), frozenset(range(8)))
        self.assertEqual(len(chorus.windows(4)), 11)
        self.assertEqual(len(chorus.FIVE), 11)
        self.assertNotIn(4, chorus.windows(4))

    def test_all_rotations(self):
        quiet = bytes(map(int, chorus.CYCLE))*4
        for start in range(11):
            self.assertIsNone(chorus.first_four(quiet[start:]))
            self.assertEqual(list(chorus.reports(quiet[start:])), [])
        self.assertEqual(list(chorus.reports([1, 0, 1, 0])), [])
        self.assertEqual(list(chorus.reports([1, 0, 1, 0, 0])), [4])
        with self.assertRaises(ValueError):
            list(chorus.reports([2]))

    def test_panel(self):
        for w, t in (("0101", 39), ("10", 325), ("0011", None)):
            engine, trace = chorus.observe(w, 512)
            self.assertEqual(chorus.first_four(trace), t)
            self.assertEqual(next(chorus.reports(trace), None), t)
            if t is not None:
                self.assertEqual(trace[t-4:t+1], bytes([1, 0, 1, 0, 0]))
                self.assertTrue(list(chorus.reports(trace[t+1:])))
            if engine != "python":
                self.assertEqual(trace, chorus.observe(w, 512, backend="python")[1])

    @unittest.skipUnless(EXE.is_file(), "needs the packed runner")
    def test_late_pocket(self):
        for w, t in (("10", 69592), ("11", None)):
            _, trace = chorus.observe(w, 69634, family="pocket")
            self.assertEqual(next(chorus.reports(trace), None), t)
            self.assertEqual(next(chorus.reports(trace[69593:]), None),
                             None if t is None else 4)


if __name__ == "__main__":
    unittest.main()
