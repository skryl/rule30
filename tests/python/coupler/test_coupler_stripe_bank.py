"""Check every tick of the comparison on an unedited Rule 30 trajectory."""
from itertools import product
from unittest import TestCase, skipUnless

from research.coupler.stripe_bank.coupler_stripe_bank import (
    FIRST, SECOND, position, read, replay, seed,
)
from research.coupler.stripe_dock.coupler_stripe_dock import install
from research.general.orbits.orbits import EXE, sample


class BankTest(TestCase):
    def test_local_encoder(self):
        for word in ("00", "01", "10", "11", "1001", "101100"):
            w = len(word)
            for a, b in ((0, 0), (0, 1), (2, 0), (1, 1), (1, 3)):
                row = seed(word, a, b)
                self.assertEqual(row.data[:w+1], word+"1")
                self.assertEqual((row.start, row.left, row.right), (10-w, "0", "0"))
                for i, bits in ((2*a, FIRST), (2*b+1, SECOND)):
                    j = position(w, i)-row.start
                    self.assertEqual(row.data[j:j+32], bits)
                self.assertEqual(row.data[w:].count("1"), 31)
                original = install(2*a+1, 2*b+2, stride=1 << w)
                length = len(row.data)-w+32
                _, traces = sample(original, [(15, 25, length)], "python")
                self.assertEqual(traces[0], row.data[w:]+"0"*32)

    @skipUnless(EXE.is_file(), "make orbit_fast for the full replay")
    def test_small_programs(self):
        for w in (2, 3, 4, 5):
            for bits in product("01", repeat=w):
                word = "".join(bits)
                for a, b in ((0, 1), (1, 0), (1, 1)):
                    _, (_, _, data), _ = replay(word, a, b)
                    self.assertEqual(data[:-2]+data[-1], word[:-2]+word[-1])
                    self.assertEqual(data[-2] != word[-2], a <= b and word[-1] == "1")

    def test_scalar(self):
        for a, b in ((0, 0), (1, 0), (0, 1)):
            engine, result, _ = replay("01", a, b, "python", 4)
            self.assertEqual(engine, "python")
            self.assertEqual(result[2], "11" if a <= b else "01")

    @skipUnless(EXE.is_file(), "make orbit_fast for the long examples")
    def test_longer(self):
        _, result, _ = replay("10011001", 3, 5, extra=128)
        self.assertEqual(result, (10751, "1", "10011011"))
        _, result, _ = replay("10011001", 5, 3)
        self.assertEqual(result, (12287, "0", "10011001"))
        _, result, _ = replay("0111", 130, 130)
        self.assertEqual(result, (25055, "1", "0101"))

    def test_silent(self):
        row = seed("1011")
        _, traces = sample(row, [(t, t+6, 6) for t in range(289)], "python")
        self.assertIsNone(read(traces))
        self.assertEqual(traces[::96], ["101110"]*4)

    def test_bad_arguments(self):
        for word, a, b in (("", 0, 0), ("1", 0, 1), ("21", 0, 0),
                           ("111", -1, 0), ("11", 1, -2)):
            with self.assertRaises(ValueError):
                seed(word, a, b)
        with self.assertRaises(ValueError):
            read(["10", "01"])
