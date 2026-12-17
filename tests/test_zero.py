from itertools import product
import unittest

from research.general.packets.relay import packed, evolve
from research.general.weighted.weighted import reference
from research.general.zero import zero_test as zero


class TestZero(unittest.TestCase):
    def test_header_and_inverse(self):
        h, mask = packed(zero.H), (1 << 27)-1
        x = h
        for _ in range(31):
            x = evolve(x | packed(zero.GUARD) << 27, 12) & mask
            self.assertNotEqual(x, h)
        self.assertEqual(evolve(x | packed(zero.GUARD) << 27, 12) & mask, h)
        self.assertEqual(len(zero.drive()), 384)
        for byte, b in product(range(256), range(4)):
            y = zero.restore(b, byte)
            self.assertEqual(evolve(y | (b << 8), 1) & 255, byte)

    def test_one_continuation_for_all_inputs(self):
        prefixes = set()
        for letters in product("+.-", repeat=3):
            word = "".join(letters)
            row, tick = zero.encode(word)
            prefixes.add(row.data[:-row.start])
            if word.count("+") < word.count("-"):
                continue
            events = list(zero.replay(word, right="10100"))
            b = int(word.count("+") != word.count("-"))
            self.assertEqual([e["state"] for e in events], [b, 2*b, b])
            self.assertEqual(events[-1]["tick"], tick+432+12*b)
            self.assertEqual(events[-1]["site"], tick-220+12*b)
        self.assertEqual(len(prefixes), 1)

    def test_arbitrary_future(self):
        for word, future in product(("", "-+", "+."), ("", "M", "A", "PABMN")):
            events = list(zero.replay(word, future, right="1"))
            q = int(word == "+.")
            self.assertEqual(events[0]["state"], q)
            self.assertEqual(events[-1]["state"], reference(future, q)[0])

    def test_square_without_sign_promise(self):
        for word in ("", "-.", "+-", "++", "-++"):
            samples = list(zero.replay(word, "BP", square=True, right="1101"))
            self.assertEqual(samples[-1]["state"], int(word.count("+") != word.count("-")))

    def test_unary(self):
        for word, expected in (("", [0]), ("-+", [0]), ("+.", [1, 0]), ("++", [1, 1, 0])):
            rows = list(zero.countdown(word))
            self.assertEqual([e["state"] for e in rows], expected)
            self.assertEqual(rows[0]["tick"], 384*(36*len(word)+1)+36)
        rows = list(zero.countdown("-", "101", from_zero=True))
        self.assertEqual([e["state"] for e in rows], [1]*36+[0])

    def test_promise(self):
        with self.assertRaises(ValueError):
            list(zero.replay("-"))
        with self.assertRaises(ValueError):
            list(zero.countdown("-"))
