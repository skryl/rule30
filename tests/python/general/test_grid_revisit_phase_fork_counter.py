"""Conditional counting with a separate zero flag and unconsumed pulse delay."""

import unittest

from research import REPO_ROOT
from research.general.grid_revisit import grid_revisit_phase_fork_counter as counter
from research.general.grid_revisit.grid_revisit_phase_fork_counter_proof import lean
from research.general.orbits.orbits import EXE, sample


class Tape(unittest.TestCase):
    def test_certificates(self):
        expected = REPO_ROOT / "Rule30" / "GridRevisitPhaseForkCounterCheck.lean"
        self.assertEqual(lean(), expected.read_text())

    def test_disjoint_operands(self):
        baseline = int(counter.band("00"), 2)
        z = int(counter.band("10"), 2) ^ baseline
        p = int(counter.band("01"), 2) ^ baseline
        self.assertEqual(z & p, 0)
        self.assertEqual(z | p, int(counter.band("11"), 2) ^ baseline)
        self.assertNotEqual(z, 0)
        self.assertNotEqual(p, 0)
        a = counter.install("1")
        b = counter.install("001", ["01", "10", "11"])
        self.assertEqual((a.left, a.right), (b.left, b.right))
        self.assertEqual((len(a.left), len(a.right)), (30691, 12226))

    def test_bad_inputs(self):
        for args in (("",), ("1", ["001"]), ("1", ["a0"])):
            with self.assertRaises(ValueError):
                counter.install(*args)
        with self.assertRaises(ValueError):
            counter.replay(0, ["10"], flip=1)


@unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
class Orbit(unittest.TestCase):
    def test_unedited(self):
        program = ["01", "10", "01", "00", "10"]
        for k in (0, 3):
            # k=3 places the first delayed pulse after the next nominal cell.
            _, visits = counter.replay(k, program, tail="11", count=8)
            c = 270*k
            for n, v in enumerate(visits):
                self.assertEqual(v.pins, (program+["11"]*3)[n])
                self.assertEqual((v.positive, v.zero), (int(c != 0), int(c == 0)))
                self.assertEqual(v.nominal, 11826+22950*n)
                self.assertEqual(v.pulse, v.nominal+34*c+12*v.positive)
                self.assertEqual(v.tap, v.nominal+34*c+500)
                self.assertEqual(v.state, "low" if c == 0 else "high")
                c += int(v.pins[v.positive])

    def test_causal(self):
        for k in (0, 1):
            _, before = counter.replay(k, ["00", "01"])
            _, after = counter.replay(k, ["00", "01"], flip=1)
            self.assertEqual(before[:2], after[:2])
            self.assertEqual(after[2].zero, 1-before[2].zero)
            self.assertEqual(after[2].tap-before[2].tap, 34 if k == 0 else -34)

    def test_absent(self):
        x = counter.install("000", ["01", "10", "11"])
        windows = [(t, t-30691*n, 2) for t in range(0, 40001, 67) for n in range(4)]
        _, cells = sample(x, windows)
        for (t, _, _), word in zip(windows, cells, strict=True):
            self.assertEqual(counter.effective(int(word[::-1], 2)), counter.pair(24+t))


if __name__ == "__main__":
    unittest.main()
