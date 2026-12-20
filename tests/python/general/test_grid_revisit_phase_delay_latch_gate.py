"""A raw OR cell across all four held states and both diagnostic writes."""

import unittest

from research import REPO_ROOT
from research.general.grid_revisit import grid_revisit_phase_delay_latch_gate as gate
from research.general.grid_revisit import grid_revisit_phase_wheel_hold as hold
from research.general.orbits.orbits import EXE, sample
from research.hidden_tile.restart.hidden_tile_restart import PIN


class Certificate(unittest.TestCase):
    def test_generate(self):
        target = REPO_ROOT / "Rule30" / "GridRevisitPhaseDelayLatchGateCheck.lean"
        self.assertEqual(gate.lean(), target.read_text())


@unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
class Pin(unittest.TestCase):
    def check_pin(self, state, program):
        x = hold.install(state, program)
        for op in program:
            state = hold.wheel.transition(state, op)
        t, j = 2647*len(program), -935*len(program)
        gates = [(t+488+1776*n, j-171-612*n, 1) for n in range(9)]
        pairs = [(t+35+1776*n, j+33-612*n, 2) for n in range(9)]
        expected = int(state != 0)
        self.assertEqual(sample(x, gates)[1], [str(expected)]*9)
        for n in (0, 2, 5):
            change = gates[n][:2]
            measured = sample(x, gates, flip=change)[1]
            self.assertEqual(measured, [str(expected)]*(n+1)+[str(1-expected)]*(8-n))
            # One full visit after an upward flip is still a transient.
            later = sample(x, pairs[n+2:], flip=change)[1]
            self.assertEqual(later, [f"{3-(2 if state == 0 else 0):02b}"]*(7-n))

    def test_bare(self):
        for i in range(4):
            self.check_pin(i, "")

    @unittest.skipUnless(PIN.is_file(), "needs hidden_tile_pin")
    def test_program(self):
        for i in range(4):
            self.check_pin(i, "+rm")


if __name__ == "__main__":
    unittest.main()
