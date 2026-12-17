import unittest

from research.forward_loom.escort.forward_loom_escort import inverse, replay
from research.forward_loom.weave.forward_loom_weave import step


class EscortTest(unittest.TestCase):
    def test_inverse(self):
        for n in range(1, 70):
            mask = (1 << n) - 1
            for c in range(4):
                x = (0x505543120AAF & mask) | (c << n)
                self.assertEqual(inverse(step(x) & mask, n, [c]), x & mask)

    def test_both_sides(self):
        self.assertEqual(replay("", 0, 2), (1165, 0, []))
        self.assertEqual(replay("1", 1, 10), (25897, 0, [84050]))
        self.assertEqual(replay("1", 1, 11), (25897, 1, []))

    def test_incoming(self):
        self.assertEqual(replay("", 1, 2, prelude=1), (50629, 1, [168417]))
