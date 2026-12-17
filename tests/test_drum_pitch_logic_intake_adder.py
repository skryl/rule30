from itertools import product
import unittest

from research.drum.pitch_logic.drum_pitch_logic import IDENTITY, NAND, check
from research.drum.pitch_logic_intake_adder.drum_pitch_logic_intake_adder import PREFIX, ROUTE, STOP, WIDTH, install, replay, select
from research.general.orbits.orbits import EXE


class FullAdderTests(unittest.TestCase):
    def test_independent_cells(self):
        self.assertEqual((len(ROUTE), len(PREFIX), STOP, WIDTH), (594, 1116, 372, 7832))
        rows = [install(2, (NAND,), u) for u in range(8)]
        for u, row in enumerate(rows):
            self.assertEqual(row.start, rows[0].start)
            self.assertEqual(row.start+len(row.data), 7825)
            want = [i for i, bit in zip((15, 54, 92), f"{u:03b}") if bit == "1"]
            got = [i for i in range(row.start, 7825) if row[i] != rows[0][i]]
            self.assertEqual(got, want)

    def test_full_adder_and_updates(self):
        # Exactly one and unanimity, followed by NAND writeback.
        both = select(0b0010, 0b1001)
        for u in range(8):
            with self.subTest(u=u):
                a, c, d = map(int, f"{u:03b}")
                _, trace = replay(2, (both, NAND), u)
                high, low = divmod(trace[0], 2)
                self.assertEqual(high, int(a+c+d >= 2))
                self.assertEqual(low, a ^ c ^ d)
                pair = 2*(u in (1, 2, 4)) + (u in (0, 7))
                self.assertEqual(trace[1:], [pair, NAND[pair]])

    def test_symmetric_functions(self):
        self.assertEqual(select(0b1100, 0b1010), IDENTITY)
        self.assertEqual({select(i, j) for i, j in product(range(16), repeat=2)},
                         set(product(range(4), repeat=4)))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_scalar_and_python(self):
        for u in range(8):
            x = replay(3, (NAND,), u, "scalar", "111")
            y = replay(3, (NAND,), u, "python", "100101")
            self.assertEqual(x[1], y[1])

    def test_wrong_operand_is_rejected(self):
        row = install(2, (NAND,), 0b111)
        with self.assertRaisesRegex(AssertionError, "input"):
            check(row, 2, (NAND,), 2, start=(14525, -6696))

    def test_invalid_arguments(self):
        for n in (-1, 16):
            with self.assertRaises(ValueError):
                select(n, 0)
            with self.assertRaises(ValueError):
                select(1, n)
        for u in (-1, 8):
            with self.assertRaises(ValueError):
                install(2, (NAND,), u)
        with self.assertRaises(ValueError):
            replay(1, (NAND,), 1)


if __name__ == "__main__":
    unittest.main()
