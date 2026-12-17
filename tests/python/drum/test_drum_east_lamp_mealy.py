import itertools
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.drum.east_lamp_mealy.drum_east_lamp_mealy import MARKER, adjusted, diagnostic, read, replay
from research.general.orbits.orbits import EXE


class MealyTests(unittest.TestCase):
    def test_adjustment(self):
        for table in range(256):
            for a, b, d in itertools.product(range(2), repeat=3):
                x = a ^ (b & d)
                y = b ^ x ^ d
                self.assertEqual((adjusted(d, table) >> (2*(2*x+y))) & 3,
                                 (table >> (2*(2*a+b))) & 3)

    def test_display(self):
        for d, a, b in itertools.product(range(2), repeat=3):
            z = list(MARKER+"0"*80)
            for i, v in ((46, d), (76, b), (86, a)):
                z[38+i] = str(v)
            self.assertEqual(read("".join(z)), (d, a, b))
            z[2] = str(1-int(z[2]))
            self.assertIsNone(read("".join(z)))
        with self.assertRaises(ValueError):
            read("0"*124)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_all_ticks(self):
        result = replay("10", ((0, 0x1e),)*2, a=0, b=1)
        self.assertEqual(result[1:], (196007, ((7247, (1, 0, 1)), (101627, (0, 1, 1))),
                                      ((93047, (1, 1)), (187427, (0, 0)))))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_output_before_reset(self):
        change, normal, flipped = diagnostic("10", ((0, 0x1e),)*2, 0, a=0, b=1)
        self.assertEqual(change, (96252, -43919))
        self.assertEqual(normal[0], flipped[0])
        self.assertEqual(normal[1], ((0, 1, 1), (0, 0)))
        self.assertEqual(flipped[1], ((0, 1, 0), (0, 0)))


if __name__ == "__main__":
    unittest.main()
