"""Regenerate and check the eastern displacement certificate."""

from pathlib import Path
import unittest

from research.quick_library.steer_picket_rim import quick_library_steer_picket_rim as rim


class RimTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.trees = rim.generate()

    def test_bounds(self):
        self.assertEqual(rim.verify(self.trees), 207)
        self.assertEqual(rim.cap(self.trees[0, 2]), 5)

    def test_lean_table(self):
        src = Path(__file__).resolve().parents[1] / "Rule30" / "QuickLibrarySteerPicketRimTable.lean"
        self.assertEqual(rim.definitions(self.trees), [
            line for line in src.read_text().splitlines() if line.startswith("def r")
        ])

    def test_invalid_rank(self):
        trees = self.trees.copy()
        trees[0, 2] = 0
        with self.assertRaisesRegex(ValueError, "eastward overrun"):
            rim.verify(trees)


if __name__ == "__main__":
    unittest.main()
