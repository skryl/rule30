import unittest

from research.march.mask.march_mask import replay
from research.march.tap.march_tap import replay as edited


class MaskTests(unittest.TestCase):
    def test_all_entries(self):
        words = set()
        for j in range(8):
            mask = f"{j:03b}"
            edits = tuple(i for i in range(3) if mask[i] == "1")
            result = replay("c", mask, 0, 0)
            self.assertEqual(result[1:], edited("c", 0, 0, 3, changes=edits)[1:])
            words.add(result[3])
        self.assertEqual(len(words), 8)

    def test_operands_and_reference(self):
        for i in range(4):
            for mask in ("0", "1"):
                replay("6", mask, i // 2, i % 2)
        self.assertEqual(replay("6e", "11", 1, 0, full=True)[1:],
                         replay("6e", "11", 1, 0, "python")[1:])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay("c", "100x", 0, 0)
