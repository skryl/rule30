import unittest

from research.general.edge_train.edge_train import board, letters, offset, replay, seed


class EdgeTrain(unittest.TestCase):
    def test_three_letters(self):
        seen = set()
        for i in range(8):
            raw = f"{i:03b}"
            word = letters(raw)
            self.assertEqual(letters(word), raw)
            seen.add(word)
            for n in (0, 1, 19):
                first, second = replay(raw, n)
                self.assertEqual(first[1:4], (word,)*3)
                self.assertEqual(first[1:5], second[1:5])
                self.assertEqual(first[5], [])
                self.assertTrue(all(0 <= t < 3 and x == offset(n)+3+t
                                    for t, x in second[5]))
        self.assertEqual(len(seen), 8)

    def test_independent_masks(self):
        row = board(seed("000"), 0)
        for raw, expected in (("100", [3]), ("010", [4, 5]), ("001", [7, 8])):
            x = board(seed(raw), 0)
            self.assertEqual([i for i in range(-17, 48) if row[16+i] != x[16+i]], expected)

    def test_eastern_tail(self):
        for b in ("010", "111", "101"):
            a = replay(b, 2)
            y = replay(b, 2, "python", "110100")
            self.assertEqual(a[0][1:], y[0][1:])
            self.assertEqual(a[1][1:], y[1][1:])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay("01")
        with self.assertRaises(ValueError):
            replay("001", -1)


if __name__ == "__main__":
    unittest.main()
