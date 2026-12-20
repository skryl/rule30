"""A shared periodic stock for all programs, and a single-site causal diagnostic."""

import unittest

from research import REPO_ROOT
from research.general.grid_revisit import grid_revisit_phase_wheel_edit as edit
from research.general.grid_revisit import grid_revisit_phase_wheel_hold as hold
from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN


class Certificate(unittest.TestCase):
    def test_regenerate(self):
        src = REPO_ROOT / "Rule30"
        self.assertEqual(edit.lean(), (src / "GridRevisitPhaseWheelEditCheck.lean").read_text())
        self.assertIn(hex(hold.offsets()), (src / "GridRevisitPhaseWheelSync.lean").read_text())

    def test_errors(self):
        with self.assertRaises(ValueError):
            hold.install(4, "+")
        with self.assertRaises(ValueError):
            hold.install(0, "bad")
        with self.assertRaises(ValueError):
            hold.replay(0, "+", flip=1)


@unittest.skipUnless(PIN.is_file() and EXE.is_file(), "needs orbit_fast and hidden_tile_pin")
class Orbit(unittest.TestCase):
    def test_common_stock(self):
        bare = hold.install(0, "")
        self.assertEqual(len(bare.left), 40596)
        for v in ("+", "rm", "++m+m+++"):
            for i in range(4):
                row = hold.install(i, v)
                self.assertEqual((row.left, row.right), (bare.left, bare.right))
                self.assertEqual(row.start % len(bare.left), 0)
                self.assertEqual(row.start+len(row.data), 122)
                self.assertEqual(row.data[:-122], hold.west(v))
                for pos in (1, 100, 50000):
                    self.assertEqual(row[row.start-pos], bare[row.start-pos])

    def test_xor(self):
        for i, expected in enumerate((0, 1, 1, 0)):
            r = hold.replay(i, "++m+m+++", 6)
            self.assertEqual(r.held, (expected,)*7)
            self.assertEqual(r.raw[0], (35, 33, f"{3-i:02b}"))

    def test_single_change(self):
        for i in range(4):
            program = "+r+r"
            base = hold.replay(i, program)
            for slot in range(len(program)):
                trial = hold.replay(i, program, flip=slot)
                self.assertEqual(base.raw[:2*slot+2], trial.raw[:2*slot+2])
                # Each remaining slot is a permutation.
                self.assertEqual(base.held != trial.held, base.programmed[slot] >= 2)

    def test_merge(self):
        for i in range(4):
            self.assertEqual(hold.replay(i, "", 4).held, (i,)*5)
            self.assertEqual(hold.replay(i, "m", flip=0).held[0], (0, 2, 1, 2)[i])


if __name__ == "__main__":
    unittest.main()
