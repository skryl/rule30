import unittest

from research.general.rule30.rule30 import Program, words
from research.track_quorum.cost.track_quorum_cost import load, moving_pairs, pulse, queue_block


class MemoryLowerTests(unittest.TestCase):
    def test_load(self):
        for east in (0, 1, 0x42):
            for hidden in words(4):
                for more in words(2):
                    n = len(hidden)
                    row = load(east, list(map(int, hidden)), list(map(int, more)))
                    self.assertEqual([row[i+1] for i in range(8)],
                                     [(east >> i) & 1 for i in range(8)])
                    actual = list(row.cone(0, n, n+len(more)))
                    self.assertEqual(actual[n][1:], tuple(map(int, hidden)))
                    self.assertEqual([r[0] for r in actual[n:-1]], list(map(int, more)))

    def test_delay(self):
        for n in (0, 1, 4, 12):
            observed = set()
            for d in range(n+1):
                row = pulse(0b1101011, n, d, 3)
                history = list(row.cone(0, 1, 2*n+2))[n:]
                self.assertFalse(any(a for a, _ in history))
                answer = tuple(b for _, b in history[:n])
                self.assertEqual(answer, (0,)*d + (1,)*(n-d))
                observed.add(answer)
            self.assertEqual(len(observed), n+1)

    def test_queue(self):
        self.assertEqual([queue_block(Program(("0",)), n) for n in range(3)],
                         [(16, 1, 1), (26, 2, 2), (35, 4, 4)])

    def test_moving(self):
        for n in range(13):
            self.assertEqual(moving_pairs(n, 128), 1 << n)
        self.assertLess(moving_pairs(9, 2), 1 << 9)

    def test_invalid(self):
        for args in ((-1, [0], []), (1, [2], []), (1, [], [-1])):
            with self.assertRaises(ValueError):
                load(*args)
        with self.assertRaises(ValueError):
            pulse(1, 2, 3)
        with self.assertRaises(ValueError):
            moving_pairs(-1, 1)


if __name__ == "__main__":
    unittest.main()
