import unittest
from itertools import product

from research.forward_loom.drum.forward_loom_drum import Report, patch, replay, rhythm, source, tape, window


class DrumTest(unittest.TestCase):
    def test_dequeue(self):
        for n in range(5):
            for bits in product("01", repeat=n):
                payload = "".join(bits)
                for a, b in product((0, 1), repeat=2):
                    word = tape(a, b, payload)
                    h = payload.count(str(b))
                    expected = 40 * (n + 1) + a + 19 * b + 20 * (14 + 141 * n + h)
                    self.assertEqual(source(word), None if a == b else expected)

    def test_isolation(self):
        for payload in ("", "0", "101", "01101100"):
            for a in (0, 1):
                x, n = patch(tape(a, 0, payload))
                y, m = patch(tape(a, 1, payload))
                self.assertEqual(n, m)
                self.assertEqual(n, 5919 + 52542 * len(payload))
                self.assertEqual(x ^ y, 1 << (n - 350))
                self.assertLess(x.bit_length(), n + 1)
                self.assertLess(y.bit_length(), n + 1)

    def test_tail_crop(self):
        for payload in ("", "01"):
            word = tape(0, 1, payload)
            x, n = window(word, 130000)
            for radius in (0, 1300, 22000, 125000):
                y, m = window(word, radius)
                self.assertEqual(x >> (n - m) & ((1 << (2 * m + 1)) - 1), y)

    def test_shortest_clock(self):
        word = "".join(map(str, rhythm()))
        self.assertEqual((word + word).find(word, 1), 1401)
        self.assertNotIn("001000101", word + word)

    def test_autonomous(self):
        for a, b in product((0, 1), repeat=2):
            expected = (Report(None, None, None, None) if a == b
                        else Report(19481, 19513, 19513, True))
            self.assertEqual(replay(tape(a, b, ""), 19513), expected)
