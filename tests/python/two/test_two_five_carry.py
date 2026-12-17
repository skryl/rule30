import itertools
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_tape.overview.double_tape import _stock
from research.general.orbits.orbits import EXE
from research.general.packets.relay import evolve, packed
from research.two.five_carry.two_five_carry import payload
from research.two.five_resume.two_five_resume import Signal, receiver


FAST = INVERSE_EXE.is_file() and EXE.is_file()


class CarryTest(unittest.TestCase):
    def test_strip_period(self):
        high = packed(_stock(201, 202)) << 22
        for a, b, c in itertools.product(range(2), repeat=3):
            word = 434656+(a ^ b)+2*(1-(b ^ c))+4*(1-c)
            raw = receiver(0, f"{a}{b}{c}", "python")
            self.assertEqual(len(raw), 7572)
            self.assertEqual(evolve(packed(raw[-7572:]), 680) & ((1 << 22)-1),
                             evolve(word | high, 58) & ((1 << 22)-1))
            end = word
            for _ in range(5120):
                end = evolve(end | high, 101) & ((1 << 22)-1)
            self.assertEqual(end, word ^ (1-c))

    def test_immediate(self):
        for a, b, c in itertools.product(range(2), repeat=3):
            self.assertEqual(payload(0, a, b, c, "python"),
                             Signal(6604, -965, 2, 0, 1, f"{a}{b}{c}"))

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_timed_write(self):
        for a, c in itertools.product(range(2), repeat=2):
            x = payload(1, a, 1, c)
            self.assertEqual(x, Signal(523724, 516155, 2, 1, 1, f"{a^(1-c)}1{c}"))


if __name__ == "__main__":
    unittest.main()
