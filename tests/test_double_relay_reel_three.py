"""Raw outputs, complete regenerated packets and exact single-cell edits."""
from itertools import product
import unittest

from research.double_relay.reel_three.double_relay_reel_three import (CODES, COMMAND, WEST, code, read, replay,
                                     start, update)
from research.general.packets.relay import evolve

WORDS = tuple(f"{i:03b}" for i in range(8))


class Three(unittest.TestCase):
    def test_period_and_packets(self):
        self.assertEqual(len(WEST), 38)
        self.assertEqual(int(WEST, 2), 5177017424)
        for word, extra in product(WORDS, range(4)):
            v = code(word)
            self.assertEqual(read(v), word)
            x = COMMAND | ((v+2048*extra) << 10)
            self.assertEqual(evolve(x, 6) & 2047, code(update(word)))
        for i in range(11):
            values = tuple((v >> i) & 1 for v in CODES)
            for j in (0, 1):
                self.assertNotEqual(values, tuple(int(update(w)[j]) for w in WORDS))

    def test_direct_cone(self):
        for word in WORDS:
            board = start(word, "111010")
            stream = replay(word, 12, right="111010")
            expected = word
            for t, row in enumerate(board.cone(-60, 10, 72)):
                if t % 6:
                    continue
                k = t//6
                i = 60-4*k
                self.assertEqual(tuple(row[i-10:i]), tuple(map(int, f"{COMMAND:010b}"[::-1])))
                self.assertEqual(tuple(row[i:i+11]), tuple(map(int, f"{code(expected):011b}"[::-1])))
                if k < 12:
                    self.assertEqual((stream[k].tick, stream[k].origin), (t, -4*k))
                    self.assertEqual(stream[k].actual, expected)
                expected = update(expected)

    def test_whole_code_at_any_visit(self):
        for word, new in product(WORDS, repeat=2):
            stream = replay(word, 24, right="1011", replace={9: new})
            self.assertEqual(stream[9].operand, new)
            self.assertEqual([v.actual for v in stream[10:]],
                             [v.actual for v in replay(new, 15)[1:]])

    def test_two_separate_pins_at_late_111(self):
        ordinary = replay("001", 50)
        for k, axis in product(range(2, 49, 2), ("A", "B")):
            changed = replay("001", 50, pin={k: axis})
            self.assertEqual(ordinary[:k], changed[:k])
            self.assertEqual(changed[k].actual, "111")
            self.assertEqual(code(changed[k].operand) ^ code("111"),
                             1 << (8 if axis == "A" else 9))
            for u, v in zip(ordinary[k:], changed[k:]):
                self.assertNotEqual(u.result[1], v.result[1])
                self.assertEqual(u.result[::2], v.result[::2])

    def test_early_and_repeated(self):
        self.assertNotEqual(code("001") ^ code("101"), 1 << 8)
        self.assertEqual(replay("001", 2, pin={0: "A"})[1].actual, "111")
        visits = replay("011", 16, pin={0: "A", 2: "B", 9: "B"})
        self.assertEqual(visits[0].operand, "111")
        self.assertEqual(visits[1].actual, "101")
        with self.assertRaises(ValueError):
            replay("011", 3, pin={1: "B"}, replace={1: "100"})
        with self.assertRaises(ValueError):
            replay("000", 3, pin={0: "C"})


if __name__ == "__main__":
    unittest.main()
