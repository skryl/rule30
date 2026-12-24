"""Stationary two-column inverse, the periodicity defect and clock geometry."""

from itertools import product
from random import Random
from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_wake import (
    dimensions, margin, unpack, values,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort import (
    plan, beat, plus,
)


def forward(bits):
    """An independent finite Rule 30 cone for the two stationary columns."""
    x = list(map(int, bits))
    depth = len(x)//2
    a, b = [], []
    while depth:
        a.append(str(x[depth-1]))
        b.append(str(x[depth]))
        x = [(30 >> (4*l+2*c+r)) & 1 for l, c, r in zip(x, x[1:], x[2:])]
        depth -= 1
    return "".join(a), "".join(b)


class TestEscortWake(TestCase):
    def test_inverse(self):
        for n in range(1, 6):
            for bits in product("01", repeat=2*n):
                self.assertEqual(unpack(*forward(bits)), "".join(bits[:n][::-1]))
        rng = Random(30)
        for n in (63, 64, 65, 128, 257, 515):
            bits = "".join(rng.choice("01") for _ in range(2*n))
            a, b = forward(bits)
            self.assertEqual(unpack(a, b), bits[:n][::-1])
            self.assertEqual(unpack(a[:-1], b[:-1]), bits[:n][::-1][:-1])

    def test_marker(self):
        for pattern in ("1", "110", "10101", "111111"):
            for s in range(21):
                # The marker is 0, the periodic continuation there is 1.
                row = "0101111001011011101011"[:s]+"0"+(pattern*40)[1:]
                w = len(pattern)
                for size in (s+w+1, s+w+20, len(row)):
                    self.assertEqual(margin(row[:size], w), s)

    def test_candidates(self):
        for g, lines in [(5, ((3, 1),)), (6, ((4, 1), None)),
                         (25, ((5, 6), (6, 7), (7, 8)))]:
            d = len(lines)
            w, t, s = dimensions(g, d)
            for i in range(8):
                if lines[i % d] is None:
                    continue
                _, itinerary = plan(g, lines, i, 1)
                a, b = lines[i % d]
                n = a*(i//d)+b
                before = beat(g, 2*d*i, (2*(5*g-1)+1)*d*i)
                after = plus(itinerary[-1], beat(g, 2*d*n, (2*(5*g-1)+1)*d*n))
                self.assertEqual(before.rays-before.time, (2*s-15*d)*i)
                self.assertEqual(after.time-before.time, 3*n*t)
                self.assertEqual(after.rays-before.rays, 3*n*w)

    def test_slices(self):
        w, _, s = dimensions(5, 1)
        observed = []
        offset = 2*s-15
        for delta in (0, 1, 0, 2):
            offset += 3*s*delta
            observed.append("1"*offset+"0"+"1"*w)
        self.assertEqual(values(5, 1, observed), [1, 1, 0, 2])
        self.assertEqual(dimensions(1191078146, 4314)[0], 930630357143897904)

    def test_invalid(self):
        for a, b in [("", ""), ("0", "00"), ("2", "1")]:
            with self.assertRaises(ValueError):
                unpack(a, b)
        with self.assertRaises(ValueError):
            margin("101", 3)
        with self.assertRaises(ValueError):
            dimensions(2, 3)


if __name__ == "__main__":
    main()
