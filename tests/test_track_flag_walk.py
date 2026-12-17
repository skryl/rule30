import itertools
import unittest

from research.compass_queue.overview.compass_queue import encode
from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.track_flag.walk.track_flag_walk import Reader, address, date, offer, replay_empty_trial, stopped
from research.track_flag.walk.track_flag_walk import following, revisit, stride, ticket
from research.track_pair_read.overview.track_pair_read import plan
from research.track_pair_read.single.track_pair_read_single import offset, span
from research.track_pair_read.overview.track_pair_read_clock import clock
from research.track_pair_read.overview.track_pair_read_serial import base, proposal


class WalkTest(unittest.TestCase):
    def test_all_three_site_pairs(self):
        for old, now in itertools.product(range(8), repeat=2):
            candidates = [evolve(old | east << 3, 1) & 7 for east in range(4)]
            self.assertEqual(stopped(old, now), now not in candidates)
        for old in range(32):
            # Center speed zero. A change in the first pair forces detection.
            now = evolve(old, 1) & 7
            if (now ^ (now >> 1)) & 1:
                self.assertTrue(stopped(old >> 1 & 7, now))

    def test_opening_cones(self):
        # The earlier two or four updates end in a row of ones.
        # Recover every compatible assignment of the unknown eastern bits.
        for steps, size in ((2, 6), (4, 10)):
            for boundaries in itertools.product(range(4), repeat=steps):
                image = (1 << size)-1
                n = size
                for east in boundaries:
                    old = east
                    for j in reversed(range(n)):
                        old = old << 1 | ((image >> j & 1) ^ bool(old & 3))
                    self.assertEqual(evolve(old, 1) & ((1 << n)-1), image)
                    image, n = old, n+2
                self.assertTrue(stopped(old >> 1 & 7, evolve(old, 1) & 7))

    def test_calendar(self):
        p = Program(("",))
        c = clock(p)
        for z in ("", "0", "1", "10", "11"):
            e = base(c.period, z)
            delay, level = plan(p, proposal(z))
            self.assertEqual(offer(c, e), (delay//c.period, 1 << level))
            self.assertIsNone(offer(c, e+1))
        # Appending 00 after a single deletion exceeds the proposed length.
        c = clock(Program(("00",)))
        self.assertIsNone(offer(c, base(c.period, "11")))

    def test_revisit(self):
        for e in range(1 << 16):
            self.assertLessEqual(ticket(32, e), e)
            if not 5 <= e % 16 <= 7:
                self.assertEqual(ticket(32, e), e)
        for z in ["", "0", "10", "11", "101"*100]:
            d = stride(z)
            for i in range(3):
                self.assertLess(revisit(z, i, 0), d)
                for k in [0, 1, 2, 42, (1 << 90)+3]:
                    e = revisit(z, i, k)
                    self.assertEqual(revisit(z, i, k+1), e+d)
                    self.assertEqual(following(z, i, e-1), e)
                    self.assertEqual(following(z, i, e), e+d)
                    b = base(32, z)
                    self.assertEqual(ticket(32, e), min(e, b))
        for i, k in [(-1, 0), (3, 0), (1, -1)]:
            with self.assertRaises(ValueError):
                revisit("", i, k)

    def test_repeat_requests(self):
        for p in (Program(("0",)), Program(("10", "1")), Program(("", "01"))):
            c = clock(p)
            for z in ("", "0", "1", "10", "11", "00011010"):
                b = base(c.period, z)
                d = stride(z)
                self.assertEqual(ticket(c.period, b), b)
                self.assertLessEqual(d*d, 32*b)
                for i in range(3):
                    for cut in [b, b+1, b+d-1, b+(1 << 90)+3]:
                        e = following(z, i, cut)
                        self.assertTrue(cut < e <= cut+d)
                        self.assertEqual(ticket(c.period, e), b)
                        self.assertEqual(offer(c, e), offer(c, b))
                        self.assertEqual(offset(c.period, e), i)
                        self.assertEqual(span(c.period, e+d)-span(c.period, e), 6*d)

    def test_never_returns(self):
        p = Program(("",))
        c = clock(p)
        self.assertEqual(address(p, 0), -8)
        for e in (0, 1, base(c.period, ""), base(c.period, "")+1, base(c.period, "1")):
            request = offer(c, e)
            t = date(c, e, request)
            m = 4*(e+1)
            pauses = {t-(5 if request else 4), t-3, *(t+m+3*i for i in range(6))}
            self.assertEqual(address(p, t)-t, -2-2*m)
            self.assertEqual(address(p, t+m)-(t+m), -3-2*m)
            for i in (t-6, t+m-1, c.period << (16*(e+2))):
                seq = [address(p, j) for j in range(i-1, i+18)]
                for j, (x, y) in enumerate(zip(seq, seq[1:]), i):
                    self.assertEqual(y-x, int(j not in pauses))

    def test_ordinary_ticks(self):
        program = Program(("0",))
        row = encode(program, "1")
        _, views = sample(row, [(t, address(program, t), 3) for t in range(256)])
        reader = Reader()
        for view in views:
            self.assertFalse(reader.read(int(view[::-1], 2)))
        self.assertEqual(reader.recent, 0)

    def test_complete_retimed_windows(self):
        for p in (Program(("",)), Program(("0",))):
            m = 4*(base(clock(p).period, "")+1)
            for w in ("", "0", "1"):
                self.assertEqual(replay_empty_trial(p, w), [m] if not w else [])
