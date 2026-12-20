"""Check every live operand and interventions without building the long receiver."""

import itertools
import unittest

from research.general.grid_revisit import grid_revisit_phase_fold as fold
from research.general.orbits.orbits import EXE
from research.hidden_tile.follow import hidden_tile_follow_phase as phase


class Placement(unittest.TestCase):
    def test_shapes(self):
        for bits in ("", "0", "1", "10100", "0"*25, "1"*25):
            for f in (0, 1):
                cmds = list(fold.commands(f, bits))
                n = len(bits)
                self.assertEqual(len(cmds), 7+4*n)
                self.assertEqual(sum(phase.SPAN[v] for v in cmds), 6930+4419*n)
                row, dock, site = fold.install(1, 0, 1, f, bits, alarm=False)
                self.assertEqual(site+44, row.start+len(row.data))
                self.assertEqual((dock.phase+dock.deadline) % 34, 18)
                self.assertEqual((row[site+13], row[site-133], row[site-400]), (1, 0, 1))
                j = site-2931
                for k, b in enumerate(bits):
                    bias = (0x196A5A515 >> ((16+26*k) % 34)) & 1
                    self.assertEqual(row[j-360], (1-int(b)) ^ bias)
                    j -= 1194+phase.SPAN[1-int(b)]

    def test_inputs(self):
        with self.assertRaises(ValueError):
            fold.install(0, 0, 0, 2, "010")
        with self.assertRaises(ValueError):
            fold.install(0, 0, 0, 0, "11?")
        with self.assertRaises(ValueError):
            fold.replay(0, 0, 0, 0, "", flip=1)


@unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
class Orbit(unittest.TestCase):
    def test_ordinary(self):
        for source in itertools.product(range(2), repeat=4):
            for bits in ("", "00", "01", "10", "11"):
                trial = fold.replay(*source, bits, alarm=False)
                a, b, c, f = source
                self.assertEqual(trial.input_bit, ((a | b) & c & f) * ("1" not in bits))
                self.assertEqual(len(trial.taps), 1+len(bits))
                self.assertIsNone(trial.reports)

    def test_override(self):
        for bits in ("000", "100", "001"):
            for k in range(4):
                a = fold.replay(1, 0, 1, 1, bits, alarm=False)
                b = fold.replay(1, 0, 1, 1, bits, flip=k, alarm=False)
                self.assertEqual(a.taps[:k+1], b.taps[:k+1])
                self.assertEqual(a.input_bit != b.input_bit, "1" not in bits[k:])

    def test_documented(self):
        a = fold.replay(1, 0, 1, 1, "10", alarm=False)
        self.assertEqual(a.taps, ((1909, 151280, 0, 1), (3447, 150787, 1, 0), (5223, 150175, 1, 1)))
        self.assertEqual(a.date, 1015796)


if __name__ == "__main__":
    unittest.main()
