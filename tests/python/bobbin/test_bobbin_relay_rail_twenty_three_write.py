from itertools import product
from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_twenty_three_write import (
    SLOT, WEST, Renewal, Trace, install, pending, pin, read, renewal,
)
from research.general.orbits.orbits import sample


class TestWrite(TestCase):
    @staticmethod
    def expected(bits, c):
        return Trace(bits, tuple((1-c)*bits[:j].count("1") for j in range(len(bits))),
                     str(c)*len(bits))

    def test_finite_prefix(self):
        self.assertEqual([len(w) for w in SLOT], [152, 152])
        for c in (0, 1):
            for word in product("01", repeat=4):
                bits = "".join(word)
                row = install(bits, c)
                self.assertEqual((len(row.data), row.left, row.right), (624, WEST, "0"))
                self.assertEqual(read(row, 7)[1], self.expected(bits+"111", c))

    def test_one_bit(self):
        a, b = (install("", c) for c in (0, 1))
        self.assertEqual([a.start+i for i, (x, y) in enumerate(zip(a.data, b.data, strict=True))
                          if x != y], [-9])
        for c, row in enumerate((a, b)):
            self.assertEqual((row.left, row.right), (WEST, "0"))
            keys = [(96*(j+1)+20, -69-56*j, 1) for j in range(100)]
            self.assertEqual(sample(row, keys)[1], [str(c)]*100)

    def test_renewal(self):
        for bits, j in [("", 0), ("", 48), ("10110001", 12), ("0010", 29)]:
            for c in (0, 1):
                row = install(bits, c)
                trace = read(row, j+1)[1]
                event = trace.contact(j)
                for trial in (False, True):
                    b = c ^ trial
                    expected = Renewal(c, str(b)*20, tuple((1-b)*i for i in range(1, 21)),
                                       str(b)*20)
                    self.assertEqual(renewal(row, j, event, 20, trial=trial)[1], expected)

    def test_pending(self):
        # Compare the entire region possibly affected by a changed record.
        for c in (0, 1):
            for j in range(4):
                a = install("1011"+"11", c)
                b = install("1011"[:j]+"0100"[j]+"1011"[j+1:]+"11", c)
                visit = 8*j + ("1011"[:j].count("1") if c == 0 else 0)
                for r in {0, visit//2, visit}:
                    tick, site = pending(j, r)
                    left = a.start-tick
                    windows = [(tick, left, 1+tick-left)]
                    s, t = (sample(row, windows)[1][0] for row in (a, b))
                    self.assertEqual([left+i for i, (x, y) in enumerate(zip(s, t, strict=True))
                                      if x != y], [site])
                    trail = [(tick+225, left-225, 451+tick-left)]
                    self.assertEqual(sample(a, trail, flip=(tick, site))[1], sample(b, trail)[1])

    def test_repeated_rewrites(self):
        bits = "10000001"
        flips = [pending(6, i) for i in range(49)]+[pending(3, 0), pending(4, 0)]
        self.assertEqual(read(install(bits), 10, flips=flips)[1], self.expected("1001101111", 0))

    def test_python_fallback(self):
        row = install("01")
        result = read(row, 3, backend="python")[1]
        self.assertEqual(result, self.expected("011", 0))
        event = result.contact(2)
        for trial in (False, True):
            a = renewal(row, 2, event, 3, trial=trial, backend="python")
            self.assertEqual(a[1], renewal(row, 2, event, 3, trial=trial)[1])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            install("01X")
        with self.assertRaises(ValueError):
            install("", 2)
        with self.assertRaises(ValueError):
            pending(0, -1)
        with self.assertRaises(ValueError):
            read(install(), 0)
        with self.assertRaises(ValueError):
            read(install("0"), 1)[1].contact(0)
        with self.assertRaises(ValueError):
            renewal(install(), 1, pin(0, 17), 1)
