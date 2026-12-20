"""Recheck the two arity separations independently of Lean."""

import unittest
from itertools import product

from research.general.lookup import cdm_split as split


class SplitTest(unittest.TestCase):
    def test_certificates(self):
        split.verify()

    def test_full_five_cones(self):
        for bits in product("01", repeat=9):
            row = "".join(bits)
            middle = "".join(str(int(row[i:i + 5] in split.FIVE)) for i in range(5))
            self.assertNotIn(middle, split.FIVE)

    def test_triple_obstruction(self):
        prefixes = {w[:-1] for w in split.TWELVE}
        suffixes = {w[1:] for w in split.TWELVE}
        for w in split.TWELVE:
            self.assertIn("111", w)
            self.assertFalse(w[:-1] in suffixes and w[1:] in prefixes)

    def test_inconsistent_program(self):
        with self.assertRaises(ValueError):
            split.synthesize("000", [0, 15, 0])


if __name__ == "__main__":
    unittest.main()
