"""Verify low-first streams, command dependence and both underflow tests."""

from itertools import product
import unittest

from research.general.grid_revisit import grid_revisit_phase_fork_wake_subtract_route as route
from research.general.grid_revisit import grid_revisit_phase_fork_wake_subtract_serial as serial
from research.general.orbits.orbits import EXE


class Fixed(unittest.TestCase):
    def test_operands(self):
        for pad in (route.SINGLE, route.COPY, route.OPPOSITE, *route.SECOND):
            western = "1011110011000100"
            rows = [route.install(1, c, western, pad=pad) for c in (0, 1)]
            self.assertEqual(rows[0].data[:16+pad[0]], rows[1].data[:16+pad[0]])
            self.assertEqual(rows[0].start, route.J-16-pad[0])
            with self.assertRaises(ValueError):
                route.install(1, 1, western, pad=pad, base=0)


@unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
class Delayed(unittest.TestCase):
    def check(self, bits, k, c, mode, flip=False):
        h = serial.replay(bits, k, c, mode=mode, flip=flip)
        d = c ^ flip
        controls = {
            "single": (d,), "copy": (d, d), "opposite": (d, 1-d),
            "second0": (1-d, 0), "second1": (1-d, 1),
            "one": (d, 0, 0), "two": (d, 0, d),
            "middle": (1, d, 1), "both": (1, d, d),
        }[mode]
        value = int(bits[::-1] or "0", 2)
        self.assertEqual(h.gate[:2], f"0{controls[0] ^ flip}" if mode in serial.DOUBLE else f"0{c}")
        for command, result, flag in zip(controls, h.results, h.flags, strict=True):
            self.assertEqual(flag, int(command and value == 0))
            value = (value-command) % (1 << len(bits))
            self.assertEqual(int(result[::-1] or "0", 2), value)

    def test_modes(self):
        for mode, c in product(serial.MODES, range(2)):
            self.check("0100010110101100", 1, c, mode)
            self.check("", 0, c, mode)

    def test_causal_zero_one(self):
        for bits, c, flip in product(("0", "1", "00", "1000", "0101"), range(2), (False, True)):
            self.check(bits, 0, c, "two", flip)
        self.check("0"*129, 2, 1, "single", flip=True)
        self.check("1"+"0"*128, 2, 1, "two")


if __name__ == "__main__":
    unittest.main()
