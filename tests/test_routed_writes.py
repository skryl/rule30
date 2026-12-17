from itertools import product
import unittest

from research.general.bank.recurrent_bank import BLOCK
from research.general.packets.relay import evolve, packed
from research.general.routed_writes.routed_writes import replay, seed


class RoutedWritesTest(unittest.TestCase):
    def test_background_and_cells(self):
        small = seed(0, 0, 4)
        big = seed(0, 0, 6)
        self.assertEqual(small.data, big.data[-len(small.data):])
        for u, x in product((0, 1), repeat=2):
            row = seed(u, x, 6)
            edits = [i for i in range(row.start, 21) if big[i] != row[i]]
            self.assertEqual(edits, [j for j, value in ((0, u), (8, x)) if value])
            state = evolve(packed(row.data), 31)
            for j in reversed(range(6)):
                self.assertEqual((state >> (52*j)) & ((1 << 52)-1), BLOCK)
                state = evolve(state, 36)

    def test_all_diagnostics(self):
        for u, x, a, b, c in product((0, 1), repeat=5):
            events = list(replay(u, x, 19, f"{a}{b}{c}"))
            self.assertEqual(events[:3], [(5, 13, 1-x), (8, 12, (1-x)^a),
                                          (11, 11, u^(1-x)^a^b)])
            result = u | (x ^ a ^ b ^ c)
            for k in range(7):
                self.assertEqual(events[3+6*k], (31+108*k, -1-48*k, result))
                self.assertEqual(events[4+6*k], (35+108*k, -3-48*k, 1-result))


if __name__ == "__main__":
    unittest.main()
