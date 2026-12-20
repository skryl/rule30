"""Two independently writable adjacent cells control a later register and alarm."""

import itertools
import unittest

from research import REPO_ROOT
from research.general.grid_revisit import grid_revisit_phase_pair as pair
from research.general.orbits.orbits import EXE


class Adjacent(unittest.TestCase):
    def test_certificate(self):
        src = REPO_ROOT / "Rule30" / "GridRevisitPhasePairCheck.lean"
        self.assertEqual(pair.lean(), src.read_text())

    def test_independent(self):
        for bits in ("", "10100"):
            baseline, dock, j = pair.install(0, 0, bits=bits, alarm=False)
            for x, y in itertools.product((0, 1), repeat=2):
                row, other, k = pair.install(x, y, bits=bits, alarm=False)
                self.assertEqual((dock, j, baseline.start), (other, k, row.start))
                changes = [i for i, (a, b) in enumerate(zip(row.data, baseline.data, strict=True),
                                                        start=row.start) if a != b]
                self.assertEqual(changes, [j+830+i for i, bit in enumerate((x, y)) if bit])

    def test_errors(self):
        with self.assertRaises(ValueError):
            pair.install(1, 2)
        with self.assertRaises(ValueError):
            pair.diagnostic(0, 0, 0, 1, "", "", 2, 1)


@unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
class Orbits(unittest.TestCase):
    def test_all_inputs(self):
        for x, y in itertools.product((0, 1), repeat=2):
            trial = pair.replay(x, y, alarm=False)
            self.assertEqual((trial.pin_site, trial.date), (67884, 453704))
            self.assertEqual((trial.result, trial.contact), (int(x <= y), int(x > y)))
            self.assertIsNone(trial.reports)

    def test_during(self):
        for d, x, y, f in itertools.product((0, 1), repeat=4):
            for tail in ("", "000", "001"):
                trial = pair.diagnostic(1, 0, 1, f, "0"+str(d), tail, x, y, alarm=False)
                self.assertEqual(trial.pins, "1"+str(d))
                self.assertEqual(trial.result, int(x <= y))
                self.assertEqual(trial.contact, int(x > y and f and "1" not in tail))


if __name__ == "__main__":
    unittest.main()
