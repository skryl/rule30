import unittest

from research.general.branches.branch import INVERSE_EXE
from research.drum.east_lamp_short.drum_east_lamp_short import diagnostic, program, replay, verify
from research.general.orbits.orbits import EXE


class ShortTests(unittest.TestCase):
    def test_joint_compiler(self):
        self.assertEqual(verify(), (256, 6240, 31200, 27840))

    def test_sharp_bound(self):
        # The high branch merges four states into one while the low branch preserves all four.
        code = program(0xe4, 0)
        self.assertEqual(sum(op >= 16 for op in code), 3)
        self.assertEqual(len(code), 11)
        self.assertEqual(code.index(6), 10)
        self.assertTrue(all(op < 16 for op in program(0xe4, 0xe4)))

    def test_invalid_tables(self):
        for low, high in ((-1, 0), (0, 256), (0, None)):
            with self.assertRaises(ValueError):
                program(low, high)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_all_ticks(self):
        observed = replay("1", ((0, 0x1e),), a=0, b=1)
        self.assertEqual(observed[1:], (101627, 3, ((93047, (1, 1)),)))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_generated_port(self):
        # The second program is independent of d and uses both generated operands.
        result = diagnostic("10", ((0, 0x1e), (0x9c, 0x9c)), 0, a=0, b=1)
        self.assertEqual(result, ((96252, -43919), ((1, 1), (1, 0)), ((1, 1), (0, 1))))


if __name__ == "__main__":
    unittest.main()
