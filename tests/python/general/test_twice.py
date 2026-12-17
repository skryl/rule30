import random
import unittest

from research.general.twice.twice import PACKET, TICKS, WIDTH, addr, advance, bit, encode, replay, start, words, write


class TwiceTests(unittest.TestCase):
    def test_all_small_inputs(self):
        for n in range(1, 8):
            for x in range(1 << n):
                expected = tuple(format((x-i) % (1 << n), f"0{n}b") for i in range(3))
                self.assertEqual(words(replay(expected[0])), expected)

    def test_long(self):
        rng = random.Random(404)
        for n in (21, 33, 64):
            x = rng.getrandbits(n)
            expected = tuple(format((x-i) % (1 << n), f"0{n}b") for i in range(3))
            self.assertEqual(words(replay(expected[0])), expected)

    def test_literal(self):
        empty, origin = encode("0"*9)
        for i in range(9):
            row, offset = encode(format(1 << i, "09b"))
            self.assertEqual(offset, origin)
            self.assertEqual(row ^ empty, 1 << (origin + addr(i)))

    def test_low_steers(self):
        for digits in ("10110", "00000", "11111"):
            a, origin = encode(digits+"0")
            b, _ = encode(digits+"1")
            self.assertEqual(advance(a, 1) ^ advance(b, 1), 1 << (origin+24))
            for u in (0, 1):
                self.assertEqual(replay(digits+"0", low=1-u), replay(digits+str(u)))

    def test_high_write_changes_later_results(self):
        self.assertEqual(words(replay("000001")), ("000001", "000000", "111111"))
        self.assertEqual(words(replay("000001", changes={2: 1})),
                         ("000001", "000100", "000011"))

    def test_whole_row_change(self):
        for word in ("00000001", "11111111", "01010101"):
            a, origin = encode(word)
            for i in range(1, len(word)):
                j = origin + addr(i)
                b = a ^ (1 << j)
                t = start(i) + 204
                self.assertEqual(advance(a, t) ^ advance(b, t), 1 << j)

    def test_sequential_changes(self):
        for x in ("10100101", "00000001", "11111111"):
            for q in ("10010101", "00000001", "11111111"):
                changes = {i: int(q[-1-i]) for i in range(1, len(q))}
                self.assertEqual(words(replay(x, changes=changes))[1:], words(replay(q))[1:])

    def test_triangular_transfer(self):
        for word in ("00000000", "00000001", "01010101", "11111110"):
            a, origin = encode(word)
            for i in range(len(word)):
                t, j = start(i)+204, origin+addr(i)
                row = advance(a, t)
                b = write(row, j, 1-bit(row, j))
                self.assertEqual(bit(advance(row, 12), j) ^ bit(advance(b, 12), j), 1)

    def test_unread_period(self):
        # Two full packets to the right suffice to check the first packet.
        for x in range(8):
            a, j = encode(format(x, "03b")+"0")
            self.assertEqual(j, 3*WIDTH)
            b = advance(a, TICKS)
            self.assertEqual(b & ((1 << WIDTH)-1), PACKET | ((x >> 2) << 123))

    def test_invalid(self):
        for word in ("", "a", "23"):
            with self.assertRaises(ValueError):
                replay(word)
        with self.assertRaises(ValueError):
            replay("010", changes={1: 0})
        with self.assertRaises(ValueError):
            replay("011", changes={0: 1})
