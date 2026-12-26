"""Arithmetic inside the fixed cycle beginning with commands 36."""

from itertools import product
import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_west_eight_logic_serial as serial


class SerialTests(unittest.TestCase):
    def test_short(self):
        base = serial.short_word(0, 0, 0, 37)
        for u, v, f in product(range(2), repeat=3):
            self.assertEqual(serial.short_word(u, v, f, 37) ^ base, 4*u + 16*v + (f << 23))
            _, regs, _ = serial.short(u, v, f, 37, "python")
            self.assertEqual(regs[5] + 2*regs[3], u+v+f)

    def test_ripple(self):
        base = serial.ripple_word(0, 0, 0, 0, 37)
        for x, u, v, g in product(range(2), repeat=4):
            value = serial.ripple_word(x, u, v, g, 37)
            self.assertEqual(value ^ base, 4*x + (u << 25) + (v << 26)
                             + (g << 39) + (g << 46) + (g << 47))
            _, regs, inputs = serial.ripple(x, u, v, g, 37, "python")
            self.assertEqual(inputs[:3], [u | v, 1-(u & v), g])
            self.assertEqual(regs[3], g & ((1-x+u+v)//2))

    def test_accounting(self):
        _, regs, inputs = serial.run(serial.short_word(0, 1, 0, 83), 32)
        serial.account(regs, inputs)


if __name__ == "__main__":
    unittest.main()
