import itertools
import unittest

from research.coupler.stripe_weft.coupler_stripe_weft import bank, direct, replay, short
from research.general.orbits.orbits import EXE


class WeftTests(unittest.TestCase):
    def test_kernel_examples(self):
        for word, value in [(bank("001"), 0xfffdbce269),
                            (bank("3", 0, latch=True), 0x6d883ce9)]:
            self.assertEqual(int("1"+word[::-1], 2), value)
            self.assertEqual(short(word), 11)

    def test_every_pair(self):
        for p, q, old, c in itertools.product("0123", "0123", range(2), range(2)):
            with self.subTest(p=p, q=q, old=old, c=c):
                direct(p+q, old, 0, False, c)

    def test_serial_parity(self):
        for m in (0, 1, 4):
            for data in ("", "0", "1", "101010", "11000110111"):
                for c in range(2):
                    a, _, delay = direct(data, 1, m, False, c)[1]
                    self.assertEqual(a, c ^ (data.count("1") % 2))
                    self.assertEqual(delay, 8 if a else 4)

    def test_second_port(self):
        for old, c, rest in itertools.product(range(2), range(2), ("", "030", "3300033")):
            a, b, delay = direct("3"+rest, old, 1, True, c)[1]
            self.assertEqual(a, 0)
            self.assertEqual(b, ((1-old) & c) ^ (rest.count("3") % 2))
            self.assertEqual(delay, 8 if b else 4)

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for packet waits")
    def test_full_flights(self):
        for a, b in ((0, 0), (1, 0)):
            u, (acc, _, delay) = replay(a, b)[1:]
            self.assertEqual(u, 12288*(1+min(2*a, 2*b+1))-1)
            self.assertEqual((acc, delay), (0, 4) if a <= b else (1, 8))
            v, result = replay(a, b, "3", 0, latch=True)[1:]
            self.assertEqual(u, v)
            self.assertEqual(result, (0, 1, 8) if a <= b else (0, 0, 4))
