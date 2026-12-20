"""Terminal count and unsaturated digital reads on the 34-tick field."""

import unittest

from research.general.grid_revisit import grid_revisit_bank as bank
from research.general.orbits.orbits import EXE


class Reference(unittest.TestCase):
    def test_taps(self):
        self.assertEqual(bank.taps(7), (-4, -5, -7, -8, -10, -15, -16))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            bank.install("0", "0", -1)
        with self.assertRaises(ValueError):
            bank.replay("0", "0", bits=9)
        with self.assertRaises(ValueError):
            bank.replay("", "")


@unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
class Register(unittest.TestCase):
    def test_count(self):
        result = bank.replay("1010", "1101", 9, bits=7)
        self.assertEqual((result.arrival, result.count, result.nwords), (17334, 528, 128))
        self.assertEqual(result.terminal, "0000110")

    def test_all_dot_products(self):
        words = set()
        for k in range(5):
            trial = bank.replay("1111", "1"*k+"0"*(4-k))
            words.add(trial.terminal)
            self.assertEqual(trial.count, 520-k)
            self.assertEqual(trial.arrival, 17368-34*k)
        self.assertEqual(len(words), 5)

    def test_receiver_depends_on_width_and_preload(self):
        x = bank.install("11", "00", 3)
        y = bank.install("11", "11", 3)
        self.assertEqual(x.start, y.start)
        self.assertEqual(x.data[:-x.start], y.data[:-y.start])
        self.assertEqual((x.left, x.right), ("0", "0"))


if __name__ == "__main__":
    unittest.main()
