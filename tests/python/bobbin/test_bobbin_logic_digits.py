from itertools import product
import unittest

from research.bobbin.logic_digits.bobbin_logic_digits import (
    DISCARD, DIVIDE, Words, decode, replay, unary,
)
from research.forward_loom_bobbin.drift.forward_loom_bobbin_drift import deposit
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


def words(limit):
    for n in range(limit + 1):
        for bits in product("01", repeat=n):
            yield "".join(bits)


class DigitsTests(unittest.TestCase):
    def test_registers(self):
        for w in words(8):
            x, y = unary(w)
            self.assertEqual(decode(x, y), w)
            self.assertTrue(2*y < x <= 3*y)
            self.assertEqual(x % 5, 3 if not w else 1 + int(w[0]))
        for x, y in ((0, 1), (1, 0), (12, 7), (14, 5), (2, 1)):
            with self.assertRaises(ValueError):
                decode(x, y)

    def test_affine_pop_on_every_short_word(self):
        for a in words(3):
            c, length = unary(a)
            for w in words(6):
                x, y = unary(w)
                p = x % 5
                next_word = w[1:] + (a if w.startswith("1") else "")
                i = x + (c-3 if p == 2 else 0)*y + (4, 4, 3, 12, 4)[p]
                j = (length if p == 2 else 1)*y + (4 if p == 3 else 0)
                self.assertEqual((i, j), tuple(5*n for n in unary(next_word)))

    def test_erase_and_divide(self):
        for n in (0, 1, 2, 5, 101):
            self.assertEqual(drive(DISCARD, (0,)*n), (DISCARD, ()))
            self.assertEqual(drive(DIVIDE, (0,)*(5*n)), (DIVIDE, (0,)*n))

    def test_shared_delay_matches_drift(self):
        nodes = Words()

        def walk(i):
            if 0 < i <= 5:
                yield i-1
            elif i:
                a, b = nodes.nodes[i]
                yield from walk(a)
                yield from walk(b)

        sample = (4, 3, 0, 1, 0, 2)
        root = nodes.repeat(nodes.text(sample), 7)
        self.assertEqual(tuple(walk(nodes.delay(root))), deposit(110, sample*7))

    def test_binary_queue_changes_and_continues(self):
        actual = replay(("10", ""), 1, "1")
        self.assertEqual(actual.headers, ((12, 5), (52, 25)))
        self.assertEqual(actual.outcome, "growing")
        self.assertEqual(actual.input_bits, 8308174406258578864006)
        self.assertLess(actual.dates[0], actual.dates[1])

    def test_binary_halt_on_empty(self):
        actual = replay(("11",), 0, "")
        self.assertEqual(actual.headers, ((3, 1),))
        self.assertEqual(actual.outcome, "empty")


if __name__ == "__main__":
    unittest.main()
