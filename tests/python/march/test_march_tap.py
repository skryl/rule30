import unittest

from research.march.tap.march_tap import replay


class TapTests(unittest.TestCase):
    def test_same_row(self):
        histories, words = [], []
        for j in range(8):
            edits = [i for i in range(3) if j & (4 >> i)]
            _, history, state, word = replay("c", 0, 0, 3, changes=edits)
            histories.append(history)
            words.append(word)
            self.assertEqual(state, (1, 1 ^ (len(edits) % 2)))
        self.assertEqual(len(set(words)), 8)
        self.assertEqual(words, ["100", "101", "111", "110", "001", "000", "010", "011"])
        for k in range(4):
            for a, x in zip(histories, words):
                for b, y in zip(histories, words):
                    self.assertEqual(a[:k] == b[:k], x[:k] == y[:k])

    def test_arbitrary_hold(self):
        args = ("3c", 1, 1, 3)
        for changes in ((), (0,), (1, 2)):
            self.assertEqual(replay(*args, changes=changes, delay=2)[1:],
                             replay(*args, "python", changes=changes, delay=2)[1:])

    def test_bad_command(self):
        for changes in ((-1,), (1, 1), (2,)):
            with self.assertRaises(ValueError):
                replay("c", 0, 0, 2, changes=changes)
        with self.assertRaises(ValueError):
            replay("6", 0, 0, 2)
