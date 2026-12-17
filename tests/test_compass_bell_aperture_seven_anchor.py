from itertools import product
import unittest

from research.compass_bell.seven_anchor.compass_bell_aperture_seven_anchor import installed, replay


class AnchoredProgram(unittest.TestCase):
    def test_binary_scans(self):
        for bits, event in (("001", 0), ("00", 1)):
            literal = replay(bits, event+1, literal=True)
            self.assertTrue(literal.marked)
            self.assertEqual(literal.data_ticks, event)
            self.assertEqual(literal, replay(bits, event+1))

    def test_later_and_quiet(self):
        self.assertEqual(replay("11", 3).data_ticks, 2)
        quiet = replay("01", 3)
        self.assertFalse(quiet.marked)
        self.assertGreater(quiet.remaining, quiet.initial_length)

    def test_prepared_tape(self):
        for n, g in ((0, 6), (3, 9)):
            row, (clock, ref) = installed(n, g, 0, 0)
            left = 1-row.start
            self.assertEqual([i for i, digit in enumerate(ref) if digit & 2],
                             [0, left, left+1])
            for a, b in product(range(2), repeat=2):
                _, (size, data) = installed(n, g, a, b)
                self.assertEqual(size, clock)
                actual = {i for i, (x, y) in enumerate(zip(data, ref)) if x != y}
                wanted = {left+15*n+i for i, flag in ((107, a), (120, b)) if flag}
                self.assertEqual(actual, wanted)


if __name__ == "__main__":
    unittest.main()
