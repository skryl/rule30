from itertools import product
from random import Random
from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_twenty_three_tally import (
    BLOCK, Trace, alternating, first, install, pending, read,
)
from research.general.orbits.orbits import sample


class TestTally(TestCase):
    @staticmethod
    def expected(signs, bits, carry):
        values = [carry]
        for sign, bit in zip(signs, bits, strict=True):
            values.append(values[-1]+int(sign+bit))
        visits = tuple((x+38*j)//2 for j, x in enumerate(values))
        hit = next((j for j, x in enumerate(values[1:]) if x < 0), None)
        return Trace(bits, tuple(values), visits), hit

    def compare(self, row, signs, bits, carry=0, **kwargs):
        trace, hit = self.expected(signs, bits, carry)
        self.assertEqual(read(row, len(signs), **kwargs)[1], trace)
        self.assertEqual(first(row, len(signs), **kwargs)[1], hit)

    def test_ordinary(self):
        self.assertEqual({len(w) for w in BLOCK.values()}, {336})
        for c in (0, 1):
            for items in product(BLOCK, repeat=2):
                signs, bits = ("".join(w) for w in zip(*items))
                row = install(signs, bits, c)
                self.compare(row, signs+"+-", bits+"00", c)

    def test_prefixes(self):
        rng = Random(31)
        for c in (0, 1):
            for _ in range(4):
                signs = "".join(rng.choices("+-", k=24))
                bits = "".join(rng.choices("01", k=24))
                self.compare(install(signs, bits, c), signs, bits, c)

    def test_negative_recovery(self):
        for period in [("-+", "10"), ("-+", "11"), ("+-", "10")]:
            row = install("", "", period=period)
            self.compare(row, period[0]*22, period[1]*22)
        signs = "-"*15+"+"*23+"-"*12
        self.compare(install(signs, "1"*50), signs, "1"*50)

    def test_raw_singletons(self):
        a = alternating("0000000")
        b = alternating("101011100")
        t = 8
        lo = b.start-t
        windows = [(t, lo, 1+t-lo)]
        x, y = (sample(row, windows)[1][0] for row in (a, b))
        self.assertEqual({lo+j for j, (r, s) in enumerate(zip(x, y, strict=True)) if r != s},
                         {pending(j)[1] for j in (0, 2, 4, 5, 6)})

    def test_late_operand(self):
        a = alternating("0010")
        b = alternating("0011")
        n = read(a, 3)[1].visits[-1]
        for r in [0, n//2, n]:
            t, site = pending(3, r)
            lo = a.start-t
            x, y = (sample(row, [(t, lo, 1+t-lo)])[1][0] for row in (a, b))
            self.assertEqual([lo+j for j, (u, v) in enumerate(zip(x, y, strict=True)) if u != v],
                             [site])
            windows = [(t+240, lo-240, 481+t-lo)]
            self.assertEqual(sample(a, windows, flip=(t, site))[1], sample(b, windows)[1])

    def test_diagnostic(self):
        bits = "101001010101101010"
        row = alternating(bits)
        self.compare(row, "+-"*9, bits)
        self.compare(row, "+-"*9, "101011010101101010", flips=[pending(4)])
        self.compare(row, "+-"*9, "111011010101101010", flips=[pending(1), pending(4, 50)])

    def test_python(self):
        self.compare(alternating("011"), "+-+", "011", backend="python")

    def test_invalid(self):
        for signs, bits in [("+", "11"), ("0", "1"), ("+", "x")]:
            with self.assertRaises(ValueError):
                install(signs, bits)
        with self.assertRaises(ValueError):
            install("", "", 2)
        with self.assertRaises(ValueError):
            install("", "", period=("", ""))
        with self.assertRaises(ValueError):
            pending(-1)
        with self.assertRaises(ValueError):
            first(alternating(""), 0)
