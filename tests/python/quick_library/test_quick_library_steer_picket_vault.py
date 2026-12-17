"""Check the quiet-visit rank certificate without invoking Lean."""
from pathlib import Path
import unittest

from research.quick_library.steer_picket_vault import quick_library_steer_picket_vault as vault


class VaultTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.trees = vault.generate()

    def test_verified_ranks(self):
        self.assertEqual(vault.verify(self.trees), 267)
        src = Path(__file__).resolve().parents[3] / "Rule30" / "QuickLibrarySteerPicketVaultRanks.lean"
        self.assertEqual(vault.definitions(self.trees), [
            line for line in src.read_text().splitlines() if line.startswith("def r")
        ])

    def test_invalid_edge(self):
        trees = list(self.trees)
        trees[1] = 268
        with self.assertRaisesRegex(ValueError, "invalid rank step"):
            vault.verify(trees)

    def test_invalid_pin(self):
        trees = list(self.trees)
        trees[0] = 0
        with self.assertRaisesRegex(ValueError, "low starting rank"):
            vault.verify(trees)


if __name__ == "__main__":
    unittest.main()
