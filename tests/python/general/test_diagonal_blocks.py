"""Independent checks of local recovery on the diagonal digit tape."""

import itertools
import unittest

from research.general.growing_word import diagonal


def undo(left, current):
    """Reverse two overlapping Rule 30 updates with the known new pair."""
    b = (current & 1) ^ bool(left)
    a = (current >> 1) ^ (b | (left >> 1))
    return 2*a + b


def unwind(window):
    """Discard the first digit on each step, using no external keys."""
    while len(window) > 1:
        window = [undo(a, b) for a, b in zip(window, window[1:])]
    return window[0]


class Blocks(unittest.TestCase):
    def test_local_inverse(self):
        for left, old in itertools.product(range(4), repeat=2):
            new = int(diagonal.PERM[left][old])
            self.assertEqual(undo(left, new), old)

    def test_moving_windows(self):
        for word in ("023213031101", "220002220222", "3223000110123"):
            _, rows = diagonal.replay(word, 14)
            for t in range(1, len(rows)):
                for k in range(1, min(7, t) + 1):
                    for i in range(k, len(rows[t-k])):
                        window = list(map(int, rows[t][i-k:i+1]))
                        self.assertEqual(unwind(window), int(rows[t-k][i]))

    def test_commands(self):
        # Table bit 2*q+x is the next command. For each fixed output y,
        # both q must map to the same command or repeated y preserves q.
        candidates = []
        for table in range(16):
            def after(q, y):
                return (table >> (2*q+(q ^ y))) & 1

            if all(after(0, y) == after(1, y) for y in range(2)):
                candidates.append(table)
            else:
                y = next(y for y in range(2) if after(0, y) != after(1, y))
                pair = (0, 1)
                for _ in range(20):
                    pair = tuple(after(q, y) for q in pair)
                    self.assertNotEqual(*pair)
        self.assertEqual(candidates, [0, 6, 9, 15])


if __name__ == "__main__":
    unittest.main()
