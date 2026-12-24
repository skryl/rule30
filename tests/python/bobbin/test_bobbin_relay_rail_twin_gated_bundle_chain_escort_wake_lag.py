"""Independent finite cone checks for the seven-in-fifteen pair path."""

from itertools import product
from pathlib import Path
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory
from unittest import TestCase

from research import REPO_ROOT
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_wake import (
    dimensions, native, unpack as stationary,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_wake_lag import (
    readings, site, units, unpack,
)


def forward(bits, moving=True):
    """Take two cells directly from a shrinking Rule 30 cone."""
    x = list(map(int, bits))
    count = len(x)//3
    a, b = [], []
    for t in range(count):
        j = 2*count-1-t-(7*t//15 if moving else 0)
        a.append(str(x[j]))
        b.append(str(x[j+1]))
        x = [(30 >> (4*l+2*c+r)) & 1 for l, c, r in zip(x, x[1:], x[2:])]
    return "".join(a), "".join(b)


class TestLag(TestCase):
    def test_small(self):
        for n in range(1, 5):
            for bits in product("01", repeat=3*n):
                cols = forward(bits)
                self.assertEqual(unpack(*cols), "".join(bits[n:2*n][::-1]))
        for a, b in [("", ""), ("100", "0"), ("12", "00"), ("00", "hi")]:
            with self.assertRaises(ValueError):
                unpack(a, b)

    def test_native(self):
        rng = Random(30)
        with TemporaryDirectory() as folder:
            exe = Path(folder)/"decode"
            src = REPO_ROOT/"research/bobbin/relay/escort_wake_decode.cpp"
            run(["c++", "-std=c++17", "-O3", "-I", REPO_ROOT/"native", src, "-o", exe],
                check=True)
            for n in (1, 15, 16, 63, 64, 65, 128, 257, 513):
                bits = "".join(rng.choice("01") for _ in range(3*n))
                expected = bits[n:2*n][::-1]
                for moving in (True, False):
                    a, b = forward(bits, moving)
                    flags = ["--sweep"] if moving else []
                    self.assertEqual((unpack if moving else stationary)(a, b), expected)
                    for engine in ("scalar", "auto"):
                        self.assertEqual(native(exe, a, b, engine, *flags)[1], expected)

    def test_kinematics(self):
        for g, d in ((2, 1), (5, 1), (16, 6), (1191078146, 4314)):
            w, t, s = dimensions(g, d)
            _, base, pitch = units(g, d)
            self.assertEqual((base, pitch), ((156*g+22)*d, 3*(78*g+22)*d))
            self.assertLess(400*pitch, t)
            for i in (0, 1, 89, 13**18):
                tick = 15*d*i + t*2*i
                low = 408 + tick - w*2*i
                self.assertEqual(site(tick)-low, base*i)
                for n in (1, 2*i+1, 21*d*(i//d)+63*d):
                    self.assertEqual(site(tick+3*n*t)-(low-3*n*s), base*i+pitch*n)
                if i:
                    self.assertLess(w+2*pitch*i, 3*t*i)
            for q in (0, 1, 256):
                bound = 21*d*q + 63*d
                self.assertLessEqual(bound, 32*(2*d*q+2*d))
                self.assertLess(w + 2*pitch*bound, 3*t*(2*d*q+2*d))

    def test_strips(self):
        g, d = 5, 1
        w, base, pitch = units(g, d)
        gaps = [base*3, base*3+pitch*10]
        for spare in (0, 50):
            size = w+gaps[1]+1+spare
            rows = ["1"*j+"0"+"1"*(size-j-1) for j in gaps]
            self.assertEqual(readings(g, d, rows), [3, 10])
        with self.assertRaises(ValueError):
            readings(g, d, [])
