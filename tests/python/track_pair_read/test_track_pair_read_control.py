import unittest

from research.compass_queue.overview.compass_queue import body
from research.general.rule30.rule30 import Program, words
from research.track_pair_read.overview.track_pair_read import written
from research.track_pair_read.overview.track_pair_read_clock import clock
from research.track_pair_read.control.track_pair_read_control import dist, install, path, proposal, rank, shift
from research.track_pair_read.overview.track_pair_read_serial import mark


class ControlTest(unittest.TestCase):
    def test_inverse_and_gap(self):
        for p in (Program(("",)), Program(("1",)), Program(("01", "0", ""))):
            c = clock(p)
            for h in words(5):
                v = written(p, h)
                a = body(h)-(body(v) << (3*max(0, len(h)-len(v))))
                key = a if len(v) <= len(h) and a >= 0 else None
                e = 16*(c.period+1)*mark(h) << (6*len(h))
                self.assertEqual(proposal(p, e), key)
                if key is not None:
                    self.assertLessEqual(dist(c.period, key), e)
                if len(h) <= 2 and c.period <= 64:
                    for k in (0, 1, 17):
                        self.assertEqual(rank((2*k+1) << e), e)

    def test_right_shift(self):
        for p in (Program(("",)), Program(("1",))):
            c = clock(p)
            rows = [(w, install(p, w)) for w in words(2)]
            # The clock below is literal. No Rule 30 simulation to the
            # giant absolute tick is claimed. Control.same proves equality.
            for h in words(1):
                v = written(p, h)
                e = 16*(c.period+1)*mark(h) << (6*len(h))
                for k in (0, 1, 9):
                    t = c.period*(2*k+1) << e
                    for dt in (-1, 0, 1):
                        x = path(p, t+dt)
                        for w, row in rows:
                            self.assertEqual(shift(row, t+dt, x), dt == 0 and h == w+v)

    def test_invalid_tick(self):
        with self.assertRaises(ValueError):
            path(Program(("",)), -1)


class WalkTest(unittest.TestCase):
    def test_speed(self):
        from research.track_pair_read.control.track_pair_read_control import walk
        p = Program(("",))
        c = clock(p)
        for t in range(1024):
            self.assertIn(walk(p, t+1)-walk(p, t), (0, 1, 2))
        # Early epochs have no excursion.
        for e in (1, 2, 3, 4, 1200, 2559):
            for d in (-1, 0, 1):
                t = (3*c.period << e)+d
                self.assertEqual(walk(p, t), t+c.blank)
        with self.assertRaises(ValueError):
            walk(p, -1)

    def test_five_observations(self):
        from research.track_pair_read.control.track_pair_read_control import alarm
        # Index 1 is the current center. No assumption on the stencil.
        for row in words(6):
            if len(row) != 6:
                continue
            x = list(map(int, row))
            rule30 = [x[i-1] ^ (x[i] | x[i+1]) for i in range(1, 5)]
            for out in (rule30, x[:4]):
                for v in (0, 1, 2):
                    if alarm(x[1:4], out[v:v+2]):
                        self.assertEqual(v, 1)
            if x[1:5] == [1, 0, 0, 0]:
                for out in (rule30, x[:4]):
                    self.assertTrue(alarm(x[1:4], out[1:3]))

    def test_static_pin(self):
        from research.track_pair_read.control.track_pair_read_control import lag, width
        p = Program(("",))
        c = clock(p)
        for h in words(1):
            e = 16*(c.period+1)*mark(h) << (6*len(h))
            # Work with the exponent and the relative date, since the
            # actual epoch midpoint has more than 2**528 binary digits.
            for epoch in (1 << e, 5 << e):
                d = width(p, epoch)
                self.assertEqual(d, 1+dist(c.period, body(h)))
                for u in (-d-1, -d, -d+1, -2, -1, 0, 1, 2, d-1, d, d+1):
                    a, b = lag(p, epoch, u), lag(p, epoch, u+1)
                    self.assertLessEqual(abs(a-b), 1)
                    for w in words(1):
                        mark_site = 1+dist(c.period, body(w))
                        self.assertEqual(a == b == mark_site, u == 0 and w == h)
