"""A bare output bit launches the next physical write. Inspect the whole suffix."""
from itertools import product
from unittest import TestCase, skipUnless

from research.coupler.stripe_bank.coupler_stripe_bank_pin import (
    THREE, bare, gate, install, layout, read_seed, replay,
)
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Row


class PinTest(TestCase):
    def test_boundary(self):
        for word in ("00", "01", "10", "11"):
            for c in range(2):
                for tail in ("", "1", "00", "110101110", "0010011101010"):
                    for t in (2, 4, 8):
                        _, cells = bare(word, c, tail, t, "python")
                        self.assertEqual(cells[-1][:2], gate(word, c))
                        self.assertEqual(cells[-2][-1], str(c | int(tail[:1] or "0")))

    def test_four_bit_programs(self):
        for a, b in ((1, 1), (0, 1), (1, 0)):
            for p in product(("00", "01", "10", "11"), repeat=2):
                self.assertEqual(layout(p), p[1]+"10"+p[0])
                if EXE.is_file():
                    _, t, rows = replay(p, a, b)
                    self.assertEqual(rows[0][0], t+1)
                    self.assertEqual(rows[1][1], rows[0][1]-2)
                    self.assertEqual(rows[1][2], gate(p[1], int(rows[0][2][-2])))

    def test_three_direct(self):
        for program in product(("00", "01", "10", "11"), repeat=3):
            word = layout(program)
            self.assertEqual(len(word), 38)
            self.assertEqual(word, program[2]+"10"+program[1]+"1"+"0"*29+program[0])
            row = Row(word+"11010", 10-len(word), left="01", right="110")
            _, out = read_seed(row, 0, program, 0, "python")
            self.assertEqual([t for t, _, _ in out], [0, 16, 18])
            self.assertEqual([j for _, j, _ in out], [8, -8, -10])

    @skipUnless(EXE.is_file(), "make orbit_fast for the long comparisons")
    def test_compact(self):
        word = layout(THREE)
        self.assertEqual(int(("1"+word[::-1]), 2), 0x6000000077)
        for a, b in ((0, 0), (1, 0)):
            _, t, out = replay(THREE, a, b, 13)
            c = int(a <= b)
            self.assertEqual(t+1, (2-c)*49152)
            self.assertEqual([int(row[-2]) for _, _, row in out], [c, 1-c, c])

    @skipUnless(EXE.is_file(), "make orbit_fast for the long transfers")
    def test_arbitrary_distance(self):
        for word, distance in (("11", 8002), ("100011", 16), ("10111010", 1536)):
            for c in range(2):
                for pad in ("010", "1011011111"*200):
                    _, views = bare(word, c, pad, distance)
                    self.assertEqual(views[-1][:-4], word[:-2])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            layout([])
        with self.assertRaises(ValueError):
            bare("11", 1, "0", 3)
        with self.assertRaises(OverflowError):
            layout(("10",)*4)
        with self.assertRaises(ValueError):
            install(("11", "00"), 0, 0, 2)
