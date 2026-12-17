import itertools
import re
import unittest

from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program
from research.track_flag.walk.track_flag_walk import date, following, offer, stride
from research.track_pair_read.overview.track_pair_read_clock import clock
from research.track_pair_read.nine.track_pair_read_nine import (Reader, address, compressed, ray_at, replay,
                                  span, trial)
from research.track_pair_read.overview.track_pair_read_serial import base


class NineTest(unittest.TestCase):
    def test_language(self):
        pattern = re.compile(r"(?=(0010{3,}100))")
        reached = set()
        for n in range(13):
            for seq in itertools.product("01", repeat=n):
                word = "".join(seq)
                r = Reader()
                actual = [i for i, b in enumerate(word) if r.read(int(b))]
                self.assertEqual(actual, [m.end(1)-1 for m in pattern.finditer(word)])
                reached.add(r.state)
        self.assertEqual(reached, set(range(9)))
        r = Reader()
        self.assertEqual([i for i, b in enumerate("0010001000100") if r.read(int(b))],
                         [8, 12])

    def test_blanks(self):
        for state in range(9):
            for count in range(50):
                test, ref = Reader(state), Reader(state)
                self.assertEqual(test.silence(count),
                                 tuple(j for j in range(count) if ref.read(0)))
                self.assertEqual(ref.state, test.state)
        with self.assertRaises(ValueError):
            Reader().read(2)
        with self.assertRaises(ValueError):
            Reader().silence(-2)

    def test_pauses(self):
        p = Program(("0",))
        c = clock(p)
        for e in (0, 3, 12, base(c.period, "")):
            o = offer(c, e)
            t = date(c, e, o)
            block = c.period << (16*(e+1))
            m = span(c.period, e)
            jump = 2*(span(c.period, e+1)-m)
            expected = [t-3] if o is not None else []
            expected.extend(t+m+1+j*block for j in range(jump-len(expected)))
            points = [t-3, block << 16]
            points += [t+m+1+j*block for j in range(22)]
            pauses = []
            for s in sorted(points):
                for tick in range(s-3, s+4):
                    x = address(p, tick)
                    self.assertTrue(11 <= tick-x <= 30+tick.bit_length())
                    self.assertEqual(x-tick, ray_at(c.period, e, tick-t, o is not None))
                    v = x-address(p, tick-1)
                    self.assertIn(v, (0, 1))
                    if not v:
                        pauses.append(tick)
            self.assertEqual(pauses, expected)
        with self.assertRaises(ValueError):
            address(p, -1)

    def test_window(self):
        p = Program(("0",))
        for w in ("", "1"):
            _, bits, hits = replay(p, w, "", "python")
            self.assertFalse(hits)
            if not w:
                (x, n, y), _ = compressed(p, w, "")
                self.assertEqual(bits, x+"0"*n+y)
        with self.assertRaises(ValueError):
            compressed(Program(("1",)), "", "")
        with self.assertRaises(ValueError):
            compressed(p, "1", "10")

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for long windows")
    def test_positive_and_loop(self):
        p = Program(("0",))
        _, bits, hits = replay(p, "", "1")
        (x, n, y), reports = compressed(p, "", "1")
        self.assertEqual(bits, x+"0"*n+y)
        self.assertEqual((len(bits), hits, reports), (149774, (149769,), (149769,)))
        self.assertFalse(replay(Program(("01",)), "1", "")[2])

    def test_heartbeat_windows(self):
        p = Program(("0",))
        c = clock(p)
        start = base(c.period, "")
        with self.assertRaises(ValueError):
            replay(p, "", "", epoch=start+1)
        # Replay all three alignments in three successive recurrences.
        # Each reader's state is cold at T-4 on every trial.
        d = stride("")
        last = None
        for k in range(3):
            phases = []
            for i in range(3):
                e = following("", i, start+k*d)
                t = date(c, e, offer(c, e))
                m = span(c.period, e)
                _, bits, hits = replay(p, "", "", epoch=e)
                (a, count, b), fast = compressed(p, "", "", epoch=e)
                self.assertEqual((bits, hits), (a+"0"*count+b, fast))
                self.assertEqual(len(bits), m+6)
                self.assertFalse(replay(p, "1", "", epoch=e)[2])
                for j in [-4, -3, -1, 0, 1, m-2, m-1, m, m+1]:
                    self.assertEqual(address(p, t+j)-(t+j), ray_at(c.period, e, j))
                if hits:
                    self.assertEqual(hits, (m+1,))
                    phases.append(i)
                    report = t+m+1
                    self.assertEqual(report+c.period, 3*(c.period << (16*(e+1)))+m+1)
                    if last is not None:
                        self.assertTrue(last < report <= 5*(last << (16*d)) <= last*last)
                    last = report
            self.assertEqual(phases, [1])

    def test_generated(self):
        p = Program(("0",))
        self.assertEqual(compressed(p, "1", "110"),
                         (("0010", 35143687, "100"), (35143689,)))
        for w, h in (("", ""), ("0", "0"), ("1", "10")):
            hits = []
            for k in range(3):
                z = "0"*k+"1"+h
                _, m, d = trial(p, w, z)
                self.assertEqual(d, 0)
                (x, n, y), found = compressed(p, w, z)
                self.assertEqual((n, y), (m-1, "100"))
                self.assertEqual(found, (m+1,) if x == "0010" else ())
                hits.extend(found)
            self.assertEqual(len(hits), 1)
