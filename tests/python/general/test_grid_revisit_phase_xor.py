"""Every fresh adjacent input, on the same clock, reverses the detector."""

import itertools
import unittest

from research import REPO_ROOT
from research.general.grid_revisit import grid_revisit_phase_xor as xor
from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN


class Certificate(unittest.TestCase):
    def test_reproducible(self):
        src = REPO_ROOT / "Rule30" / "GridRevisitPhaseXorCheck.lean"
        self.assertEqual(xor.lean(), src.read_text())
        self.assertEqual(xor.before(0)[0] % (1 << 835), xor.before(1)[0] % (1 << 835))

    def test_errors(self):
        with self.assertRaises(ValueError):
            xor.install(2, "1")
        with self.assertRaises(ValueError):
            xor.install(1, "1_")
        with self.assertRaises(ValueError):
            xor.replay(0, "", flip=0)


@unittest.skipUnless(PIN.is_file() and EXE.is_file(), "needs orbit_fast and hidden_tile_pin")
class Orbit(unittest.TestCase):
    def test_west_does_not_use_state(self):
        first, dock, j = xor.install(0, "001", alarm=False)
        for start in (0, 1):
            for x in "01":
                row, other, k = xor.install(start, x+"01", alarm=False)
                self.assertEqual((dock, j, first.start), (other, k, row.start))
                self.assertEqual(first.data[:-xor.WIDTH], row.data[:-xor.WIDTH])
                self.assertEqual(row[k+834], int(x))
                self.assertEqual(row[k+835], 1-start)

    def test_every_triple(self):
        for start, *data in itertools.product((0, 1), repeat=4):
            bits = "".join(map(str, data))
            trial = xor.replay(start, bits, alarm=False)
            self.assertEqual(trial.contact, 1-((start+sum(data)) % 2))
            self.assertEqual(len(trial.visits), 3)
        for start in (0, 1):
            self.assertEqual(xor.replay(start, "", alarm=False).contact, 1-start)

    def test_flip(self):
        for start, bits in ((0, "1011"), (1, "0100")):
            base = xor.replay(start, bits, alarm=False)
            self.assertEqual(base.date, 857718)
            for k in range(len(bits)):
                other = xor.replay(start, bits, flip=k, alarm=False)
                self.assertEqual(base.contact, 1-other.contact)
                self.assertEqual(base.visits[:k], other.visits[:k])
                for i in range(k, len(bits)):
                    self.assertEqual(base.visits[i][:3], other.visits[i][:3])
                    self.assertEqual(base.visits[i][4], 1-other.visits[i][4])


if __name__ == "__main__":
    unittest.main()
