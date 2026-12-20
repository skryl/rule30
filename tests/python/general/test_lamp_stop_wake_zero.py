"""The live second delay digit gates the wake on an otherwise unchanged row."""

import unittest

from research.general.grid_revisit import grid_revisit_phase_fork_wake_half as source
from research.general.lamp_stop import octave_wake_zero as zero
from research.general.orbits.orbits import EXE, sample


class WakeZero(unittest.TestCase):
    def test_certificate(self):
        self.assertEqual(zero.lean(), zero.CHECK.read_text())
        self.assertEqual(len(list(zero.profiles())), 16)
        for odd, _, d, r, byte, _ in zero.profiles():
            self.assertEqual(byte & 1, int(d and not odd and not r))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_live_digit(self):
        for delay in range(5):
            # Read zeros exactly 'delay' times, end with a one.
            data = "0" if delay else "1"
            operands = "0"*(delay-1)+"1" if delay else ""
            row = source.install("1", data, operands)
            t = source.epoch(delay)+229+68*(delay//2)
            j = source.point(delay)
            probes = [(t, t+j-4, 1), (t, t+j+16, 1), (t+22, t+j+17, 1)]
            _, ordinary = sample(row, probes, "auto")
            _, changed = sample(row, probes, "auto", flip=(t, t+j-4))
            live, gated = (delay//2) & 1, 1-(delay & 1)
            self.assertEqual(list(map(int, ordinary)), [live, gated, gated & (1-live)])
            self.assertEqual(list(map(int, changed)), [live, gated, gated & live])


if __name__ == "__main__":
    unittest.main()
