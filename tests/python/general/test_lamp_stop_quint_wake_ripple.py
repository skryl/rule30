"""Ripple sums, physical return ports, and operand-independent carry choice."""

from itertools import product
import unittest

from research.general.lamp_stop import quint_wake_ripple as ripple
from research.general.orbits.orbits import EXE, sample
from research.hidden_tile.restart.hidden_tile_restart import PIN


@unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
class Ripple(unittest.TestCase):
    def test_fresh_input_at_every_stage(self):
        for a, b in product(("00", "01", "10", "11"), repeat=2):
            for c in (0, 1):
                _, actual = ripple.run(a, b, c)
                self.assertEqual(actual, f"{int(a, 2)+int(b, 2)+c:03b}")

    def test_single_orbit(self):
        a, b = "10110100", "01011101"
        row = ripple.load(a, b)
        _, result = sample(row, ripple.windows(a, b))
        self.assertEqual("".join(reversed(result)), "100010001")
        t = j = 0
        spans, expected = [], []
        carry = 0
        for p in ripple.digits(a, b):
            spans.append((t+1260, j-420+75, 1))
            expected.append(str(carry))
            carry = (p+carry)//2
            t += ripple.TICKS[p]
            j -= 780
        spans.append((t, j+75, 1))
        expected.append(str(carry))
        self.assertEqual(sample(row, spans)[1], expected)

    def test_carry_reuse(self):
        a, b = "1100101010", "0011010101"
        zero, one = [ripple.load(a, b, c) for c in (0, 1)]
        self.assertEqual(zero.start, one.start)
        self.assertEqual(zero.data[:-zero.start], one.data[:-one.start])
        self.assertEqual(ripple.run(a, b, 0)[1], "0"+"1"*10)
        self.assertEqual(ripple.run(a, b, 1)[1], "1"+"0"*10)

    def test_bad_inputs(self):
        for a, b in [("", ""), ("010", "1"), ("0x1", "010")]:
            with self.assertRaises(ValueError):
                ripple.load(a, b)
        with self.assertRaises(ValueError):
            ripple.load("0", "0", 2)


if __name__ == "__main__":
    unittest.main()
