import unittest

from research.drum.pitch_logic.drum_pitch_logic import IDENTITY, NAND
from research.drum.pitch_logic_east.drum_pitch_logic_east import PAUSE, TRANSFER, install, replay
from research.general.orbits.orbits import EXE


class PitchEasternInputTests(unittest.TestCase):
    def test_common_program(self):
        self.assertEqual(len(TRANSFER), 560)
        rows = [install(2, (NAND,), u) for u in range(4)]
        for row, want in zip(rows, ([], [219], [209], [209, 219])):
            self.assertEqual(row.start, rows[0].start)
            self.assertEqual(row.start+len(row.data), 698)
            self.assertEqual([i for i in range(row.start, 698) if row[i] != rows[0][i]], want)

    def test_both_lanes_and_later_writes(self):
        swap = (0, 2, 1, 3)
        for u in range(4):
            for flip in (False, True):
                packet = u ^ (2 if flip else 0)
                _, trace = replay(2, (NAND, swap), u, flip=flip)
                self.assertEqual(trace, [packet, NAND[packet], swap[NAND[packet]]])

    def test_quiet_delay(self):
        self.assertEqual(len(PAUSE), 15)
        for u in range(4):
            for flip in (False, True):
                packet = u ^ (2 if flip else 0)
                _, trace = replay(3, (NAND,), u, flip=flip, wait=1+3*u)
                self.assertEqual(trace, [packet, NAND[packet]])
        with self.assertRaises(ValueError):
            install(2, (), 0, wait=-1)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_changed_east_and_reference(self):
        for flip in (False, True):
            actual = replay(2, (IDENTITY,), 1, "scalar", flip=flip)
            other = replay(2, (IDENTITY,), 1, "python", "1011001", flip=flip)
            self.assertEqual(actual[1], other[1])


if __name__ == "__main__":
    unittest.main()
