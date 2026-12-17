import itertools
import random
import re
import unittest

from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program
from research.track_flag.walk.track_flag_walk import date, offer
from research.track_pair_read.overview.track_pair_read_clock import clock
from research.track_pair_read.overview.track_pair_read_serial import base, label, proposal
from research.track_pair_read.shift.track_pair_read_shift import previous
from research.track_pair_read.single.track_pair_read_single import (Reader, address, compressed, offset, opening,
                                    ray_at, replay, span, trial)


def words(n):
    return map("".join, itertools.product("01", repeat=n))


class SingleTest(unittest.TestCase):
    def test_stream(self):
        pattern = re.compile(r"(?=(001(?:00){16,}100))")
        rng = random.Random(302)
        cases = ["00"+"1"+"0"*n+"100" for n in range(121)]
        cases += ["1"*a+"0"*b+"1"+"0"*c+"1"+"0"*d+"1"
                  for a, b, c, d in itertools.product(range(2), range(4),
                                                     (31, 32, 33, 34), range(4))]
        cases += ["".join("0"*rng.randrange(58)+"1" for _ in range(90))+"00"
                  for _ in range(12)]
        for bits in cases:
            r = Reader()
            found = [i for i, b in enumerate(bits) if r.read(int(b))]
            self.assertEqual(found, [m.end(1)-1 for m in pattern.finditer(bits)])

    def test_states(self):
        reached = {0}
        for _ in range(40):
            more = set()
            for s in reached:
                for b in range(2):
                    r = Reader(s)
                    r.read(b)
                    more.add(r.state)
            reached.update(more)
        self.assertEqual(reached, set(range(39)))
        for s in sorted(reached):
            direct = Reader(s)
            hits = []
            for n in range(141):
                fast = Reader(s)
                self.assertEqual(fast.silence(n), tuple(hits))
                self.assertEqual(fast.state, direct.state)
                if direct.read(0):
                    hits.append(n)
        with self.assertRaises(ValueError):
            Reader().read(2)
        with self.assertRaises(ValueError):
            Reader().silence(-1)

    def test_offset(self):
        for period in (32, 64, 512, 1 << 136):
            for n in range(9):
                for z in words(n):
                    e = base(period, z)
                    for t in (e-1, e, e+1):
                        a = label(period, t)
                        self.assertEqual(offset(period, t), (len(a)-len(proposal(a))) % 3)
                        jump = 2*(span(period, t+1)-span(period, t))
                        self.assertTrue(4 <= jump <= 20)

    def test_clock(self):
        for a in ("", "0"):
            p = Program((a,))
            c = clock(p)
            for e in (0, 1, 3, 19, base(c.period, ""), base(c.period, "1")):
                o = offer(c, e)
                t = date(c, e, o)
                m = span(c.period, e)
                for center in (0, m, (c.period << (16*(e+2)))-t):
                    for j in range(center-6, center+24):
                        x = address(p, t+j)
                        self.assertIn(address(p, t+j+1)-x, (0, 1))
                        self.assertEqual(x-t-j, ray_at(c.period, e, j, o is not None))
                        self.assertTrue(14 <= t+j-x <= 35+(t+j).bit_length())
        with self.assertRaises(ValueError):
            address(Program(("",)), -1)

    def test_inverse_columns(self):
        for n in range(5):
            for mid in words(n):
                header = "1"+mid+"1"
                size = len(header)+300
                rows = [int(header[::-1], 2) << 300]
                for _ in range(3):
                    rows.append(previous(rows[-1], size))
                for r in (-1, -2, -6, -19, -211, -299):
                    bits = [rows[3] >> (300+r) & 1]
                    bits.extend(rows[j] >> (299+r) & 1 for j in (2, 1, 0))
                    self.assertEqual(opening(header, r), "".join(map(str, bits)))

    def test_small_physical(self):
        for a in ("", "0", "1"):
            p = Program((a,))
            (first, count, last), reports = compressed(p, "", "")
            _, bits, hits = replay(p, "", "", "python")
            self.assertEqual(bits, first+"0"*count+last)
            self.assertEqual(hits, reports)
            self.assertFalse(replay(p, "1", "", "python")[2])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for long windows")
    def test_positive_and_loop(self):
        p = Program(("0",))
        _, bits, hits = replay(p, "", "1")
        (first, count, last), reports = compressed(p, "", "1")
        self.assertEqual(bits, first+"0"*count+last)
        self.assertEqual((len(bits), hits, reports), (149776, (149771,), (149771,)))
        loop = Program(("01",))
        self.assertEqual(list(loop.states("1", 3))[-1][1], "01")
        self.assertFalse(replay(loop, "1", "")[2])

    def test_generated_head(self):
        p = Program(("0",))
        self.assertEqual(list(p.states("1", 3)), [(0, "1"), (0, "0"), (0, "")])
        for w, h in (("", ""), ("0", "0"), ("1", "10")):
            all_hits = []
            for k in range(3):
                z = "0"*k+"1"+h
                _, m, d = trial(p, w, z)
                self.assertEqual(d, 0)
                (first, count, last), hits = compressed(p, w, z)
                self.assertEqual((count, last), (m+1, "100"))
                self.assertEqual(hits, (m+3,) if first == "0010" else ())
                all_hits.extend(hits)
            self.assertEqual(len(all_hits), 1)
        self.assertEqual(compressed(p, "1", "110"), (("0010", 35143689, "100"), (35143691,)))

    def test_controls(self):
        with self.assertRaises(ValueError):
            trial(Program(("00",)), "1", "11")
        with self.assertRaises(ValueError):
            compressed(Program(("0",)), "1", "10")
        with self.assertRaises(ValueError):
            replay(Program(("0",)), "", "10")
