import unittest
from itertools import product

from research.drum.pitch_logic.drum_pitch_logic import IDENTITY, NAND, check, commands, install, replay
from research.general.orbits.orbits import EXE


class PitchLogicTests(unittest.TestCase):
    def test_every_update_and_input(self):
        for f in product(range(4), repeat=4):
            self.assertEqual(len(commands(2, f)), 120)
            for u in range(4):
                with self.subTest(f=f, u=u):
                    self.assertEqual(replay(2, (f,), u)[1], [u, f[u]])

    def test_independent_input_cells(self):
        program = (NAND, IDENTITY)
        rows = [install(2, program, u) for u in range(4)]
        for row, want in zip(rows, ([], [2], [-1], [-1, 2])):
            self.assertEqual(row.start, rows[0].start)
            self.assertEqual([i for i in range(row.start, 5) if row[i] != rows[0][i]], want)

    def test_nand_writeback_and_reuse(self):
        for u, expected in enumerate(([0, 2, 2, 2], [1, 3, 1, 3],
                                      [2, 2, 2, 2], [3, 1, 3, 1])):
            self.assertEqual(replay(2, (NAND,)*3, u)[1], expected)

    def test_mixed_program_and_quiet_groups(self):
        swap = (0, 2, 1, 3)
        program = (swap, NAND, (1, 2, 3, 0))
        for u in range(4):
            expected = [u]
            for f in program:
                expected.append(f[expected[-1]])
            self.assertEqual(replay(3, program, u, "python", "10011")[1], expected)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_scalar_and_auto(self):
        # R=6 has the same residue modulo 5 as the Pitch address code.
        program = ((2, 1, 3, 0), NAND)
        for u in range(4):
            actual = replay(6, program, u)[1]
            self.assertEqual(replay(6, program, u, "scalar", "101")[1], actual)

    def test_both_high_deletions(self):
        # In the identity case both high lamps affect the next front lane.
        for u, column in ((2, 4), (3, 2)):
            for j in range(1, 6):
                _, trace = replay(2, (IDENTITY, NAND), u, drop=5*j+column)
                self.assertEqual(trace, [u, u & 1, NAND[u & 1]])

    def test_late_nand_contact(self):
        program = (NAND,)*3
        self.assertEqual(replay(2, program, 1, drop=40+7)[1], [1, 3, 3, 1])
        # On 10 the erased high yields 00. Both map to 10 under NAND.
        self.assertEqual(replay(2, program, 2, drop=9)[1], [2, 2, 2, 2])

    def test_program_is_checked_even_when_output_matches(self):
        # NAND and identity agree on 10. The actual control words still differ.
        row = install(2, (IDENTITY,), 2)
        with self.assertRaisesRegex(AssertionError, "command"):
            check(row, 2, (NAND,), 2)

    def test_reject_invalid(self):
        for f in ((0, 1, 2), (0, 1, 2, 4), (0, -1, 2, 3)):
            with self.assertRaises(ValueError):
                commands(2, f)
        for size, u in ((1, 0), (2, -1), (2, 4)):
            with self.assertRaises(ValueError):
                install(size, (NAND,), u)
        for drop in (-3, 2, 8, 9, 32, 47):
            with self.assertRaises(ValueError):
                replay(2, (NAND,), 3, drop=drop)


if __name__ == "__main__":
    unittest.main()
