"""Continuous moving marker, one-site mode selection and phase-sensitive startup."""

import unittest

from research.general.grid_revisit import grid_revisit_phase_fork_wake_subtract_epoch_rotor_gate as gate
from research.general.orbits.orbits import EXE


class RotorGate(unittest.TestCase):
    def test_one_pin(self):
        self.assertEqual(gate.MARKER, "100010111000")
        for value in (4, 12):
            a = gate.install(value)
            b = gate.install(value, asleep=True)
            self.assertEqual((a.start, a.left, a.right), (b.start, b.left, b.right))
            diff = [i+a.start for i, (x, y) in enumerate(zip(a.data, b.data, strict=True)) if x != y]
            self.assertEqual(diff, [gate.PORT-9])

    @unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
    def test_underflow(self):
        for v in range(16):
            result = gate.replay(v, 32)
            self.assertEqual(result.hits, (272*v+151, 272*v+4503))
            for i, turn in enumerate(result.turns):
                n = (v-i) % 16
                self.assertEqual(int(turn.word[::-1], 2), gate.seed(n))
                self.assertEqual(8*turn.high+turn.low, n)
                self.assertEqual(turn.flag, int(turn.low == 0))
                self.assertEqual(turn.following_high, turn.high ^ turn.flag)

    @unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
    def test_suppression(self):
        for m in (4, 20):
            result = gate.replay(4, 39, suppress=m)
            self.assertEqual(result.hits, () if m == 4 else (1239,))
            self.assertEqual(result.turns[m].flag, 1)
            self.assertEqual(result.turns[m].following_high, 0)
            self.assertEqual([x.low for x in result.turns], [(4-i) % 8 for i in range(39)])

    @unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
    def test_two_inputs(self):
        for v in (4, 12):
            idle = gate.replay(v, 32, asleep=True)
            self.assertEqual(idle.hits, ())
            self.assertEqual([x.low for x in idle.turns], [4, 6]*16)
            self.assertTrue(all(x.high == v//8 and not x.flag for x in idle.turns))
            for m in (0, 1, 10, 11):
                run = gate.replay(v, 42, asleep=True, enable=m)
                if m % 2:
                    self.assertEqual(run.hits, ())
                else:
                    self.assertEqual(run.hits, tuple(range((m+v)*272+151, 42*272, 4352)))


if __name__ == "__main__":
    unittest.main()
