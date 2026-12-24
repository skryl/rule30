"""Nominal alignment and small finite experiments near the trigger."""
import unittest
from itertools import product

from research.bobbin.relay.bobbin_relay_rail_twenty_three_strike_sparse import (
    CYCLE, coefficients, compact, target,
)
from research.bobbin.relay.bobbin_relay_rail_twenty_three_strike_pins import words


class TestSparse(unittest.TestCase):
    def test_alignment(self):
        for t, bits in product(range(46), product("01", repeat=3)):
            d, = coefficients(t, *bits)
            self.assertLess(d, 23)
            for i in (2, 12, 555):
                aligned = (t + d*pow(2, 11*(34*i+36), 46)) % 46
                self.assertEqual(aligned, target(t, "".join(bits)))
                self.assertEqual((CYCLE*2)[aligned:aligned+3], "".join(bits))

    def test_arbitrary_width(self):
        data = ("01101001"*200, "10"*800, "00001111"*200)
        t = 1579
        result = coefficients(t, *data)
        self.assertEqual(len(result), len(data[0]))
        for digit, bits in zip(result, zip(*data)):
            t = (t+24*digit) % 46
            self.assertEqual((CYCLE*2)[t:t+3], "".join(bits))

    def test_raw_pins(self):
        for stride in (0, 230):
            through = 2400
            history = list(words(0, "000000", through+5*stride))
            expected = {}
            for t in range(through-1):
                window = tuple("".join(history[t+j+i*stride][i] for i in (3, 4, 5))
                               for j in range(3))
                expected.setdefault(window, t)
            self.assertEqual(compact(through, stride=stride)[1], expected)

    def test_bad_input(self):
        with self.assertRaises(ValueError):
            coefficients(7993, "", "", "")
        with self.assertRaises(ValueError):
            coefficients(0, "0", "", "")
        with self.assertRaises(ValueError):
            target(0, "1000")


if __name__ == "__main__":
    unittest.main()
