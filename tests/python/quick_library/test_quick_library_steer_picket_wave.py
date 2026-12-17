"""Compare unedited and diagnostic thirteen-gap Picket runs."""
from itertools import product
import unittest

from research.quick_library.steer_picket_wave.quick_library_steer_picket_wave import DATES, PINS, replay


class WaveTest(unittest.TestCase):
    def test_all_commands(self):
        for a, b in product(range(2), repeat=2):
            for suffix in ("", "011000111" * 88):
                with self.subTest(a=a, b=b, suffix_length=len(suffix)):
                    _, first, hit = replay(a, b, suffix)
                    self.assertEqual(first[93] == 4, bool(a or b))
                    self.assertEqual(hit, 656 if (a, b) == (1, 0) else None)
                    if hit is not None:
                        self.assertEqual(tuple(first.values()), DATES)

    def test_every_cut(self):
        for j, pin in enumerate(PINS[1:], 1):
            with self.subTest(pin=pin):
                _, first, hit = replay(1, 0, "101" * 333, cut=pin)
                self.assertEqual(first[pin], DATES[j])
                self.assertIsNone(first[2])
                self.assertIsNone(hit)

    def test_invalid_cut(self):
        with self.assertRaises(ValueError):
            replay(0, 0, cut=9)
        with self.assertRaises(ValueError):
            replay(1, 0, cut=2)


if __name__ == "__main__":
    unittest.main()
