import itertools
import random
import unittest

from research.compass_queue.overview.compass_queue import body, encode
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Program, words
from research.track_pair_read.overview.track_pair_read import plan, written
from research.track_pair_read.overview.track_pair_read_clock import clock
from research.track_pair_read.overview.track_pair_read_serial import (
    Monitor, appointment, base, label, panel, proposal, ray,
)


class SerialTest(unittest.TestCase):
    def test_block_decoder(self):
        for period in (32, 64, 128, 256, 1048576):
            for z in words(6):
                lo = base(period, z)
                hi = lo+(16*(period+1) << (3*len(z)))-1
                self.assertEqual(label(period, lo), z)
                self.assertEqual(label(period, hi), z)

    def test_packed(self):
        randomizer = random.Random(310)
        tables = [
            Program(("",)), Program(("01", "0")), Program(("1",)*8),
            Program(("10000", "00100", "01000", "0", "00110")),
        ]
        for length in range(1, 11):
            tables.append(Program(tuple(
                "".join(randomizer.choices("01", k=randomizer.randrange(7)))
                for _ in range(length)
            )))
        for p in tables:
            for w in words(7):
                v = written(p, w)
                self.assertEqual(clock(p).packed(len(w), int(w[::-1] or "0", 2)),
                                 (body(w), len(v), body(v) if len(v) <= len(w) else None))

    def test_long_lanes(self):
        randomizer = random.Random(516)
        for p in (Program(("1", "0")), Program(("01", "", "1", "0", "", "0", "", "1"))):
            for n in (1, 8, 16, 23, 27):
                for h in ("1"*n, "0"*n, "".join(randomizer.choices("01", k=n))):
                    v = written(p, h)
                    self.assertEqual(clock(p).packed(len(h), int(h[::-1], 2)),
                                     (body(h), len(v), body(v) if len(v) <= n else None))

    def test_direct_absolute_clock(self):
        for p in (Program(("",)), Program(("0",)), Program(("1",))):
            c = clock(p)
            for z in ("", "0", "1", "10", "11"):
                e = base(c.period, z)
                h = proposal(z)
                seed = 3 << (2*e)
                for index in (0, 1, 7, (8*c.period << (3*len(h)))-1):
                    epoch = e+index
                    wait, j = plan(p, h)
                    for a in (True, False):
                        date = wait//c.period + ((3 if a else 7) << j)
                        probe = appointment(epoch, date, a)
                        self.assertEqual(probe%3, 2 if a else 1)
                        for fun in (c.ray, lambda t: ray(p, t)):
                            self.assertEqual(fun(probe), -3-index)
                            self.assertEqual(fun(probe-1), c.blank)
                            self.assertEqual(fun(probe+1), c.blank)
                for t in (0, 1, seed-1, seed, seed+1):
                    target = -2 if t == seed else c.blank
                    self.assertEqual(ray(p, t), target)
                    self.assertEqual(c.ray(t), target)

    def test_register(self):
        for bits in itertools.product((False, True), repeat=9):
            r = Monitor()
            high = []
            for tick, bit in enumerate(bits):
                if bit:
                    high.append(tick%3)
                self.assertEqual(r.read(tick, bit), bit and high[-2:] == [0, 2])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast to replay the original dates")
    def test_reduced_photographs(self):
        # Replay the early halves of the proved temporal equalities.
        # The full repeating timestamps are too large to run directly.
        for p in (Program(("0",)), Program(("1",)), Program(("",))):
            period = panel(p).P
            for w in ("", "0", "1", "11"):
                row = encode(p, w)
                r = Monitor()
                for h in words(2):
                    start, level = plan(p, h)
                    width = 8*period << level
                    dates = [start+(d*period << level) for d in (3, 7)]
                    _, (a, b) = sample(row, [(t, t-2-width, width) for t in dates])
                    self.assertFalse(r.read(0, True))
                    found = False
                    for u, v in zip(reversed(b), reversed(a)):
                        self.assertFalse(r.read(1, u == "1"))
                        found |= r.read(2, v == "1")
                    self.assertEqual(found, h == w+written(p, h))
