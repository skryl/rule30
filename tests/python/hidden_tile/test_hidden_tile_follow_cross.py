"""Both bits of the wheel are generated before its first instruction."""

from itertools import product
import unittest

from research.general.grid_revisit import grid_revisit_phase_wheel as wheel
from research.general.orbits.orbits import EXE
from research.hidden_tile.follow.hidden_tile_follow_cross import install, replay
from research.hidden_tile.restart.hidden_tile_restart import PIN


@unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
class Cross(unittest.TestCase):
    def test_independent_bits(self):
        for a, b, c, d in product(range(2), repeat=4):
            e = (a | b) & c
            report = replay(a, b, c, str(d), alarm=False)
            self.assertEqual(report.source, (a | b, e, 1-e))
            self.assertEqual(report.later[0::2], (6522+34*e, d))
            self.assertEqual(report.states, (2*e+1-d,))
            self.assertEqual(report.output, int(not (e or d)))

    def test_common_row(self):
        x, dock = install(0, 1, 0, "0HN", 2, alarm=False)
        y, other = install(1, 0, 1, "1NN", 2, alarm=False)
        self.assertEqual((dock, x.start), (other, y.start))
        # The 4,125 source cells before the local origin and three
        # 4,983-cell sections are the only variable part of the tape.
        cut = 4125+44+4983*3
        self.assertEqual(x.data[:-cut], y.data[:-cut])
        self.assertNotEqual(x.data[-cut:], y.data[-cut:])

    def test_intervention(self):
        old = replay(1, 0, 1, "0NHN", alarm=False)
        new = replay(1, 0, 1, "0NHN", alarm=False, flip=True)
        self.assertEqual(old.source, new.source)
        self.assertEqual(old.later[2], new.later[2])
        self.assertEqual(old.later[0]-new.later[0], 34)
        self.assertEqual((old.states, new.states), ((3,), (1,)))
        self.assertEqual((old.output, new.output), (0, 1))

    def test_user_program(self):
        # Copy the timing bit to the payload coordinate and invert the old payload.
        transform = (2, 0, 3, 1)
        code = wheel.library()[transform]
        for e, d in product(range(2), repeat=2):
            result = replay(1, 0, e, str(d), len(code), code=code, alarm=False)
            self.assertEqual(result.states[-1], transform[result.states[0]])
            self.assertEqual(result.output, int(transform[2*e+1-d] == 1))


if __name__ == "__main__":
    unittest.main()
