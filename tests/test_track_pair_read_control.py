import unittest

from compass_queue import body
from rule30 import Program, words
from track_pair_read import written
from track_pair_read_clock import clock
from track_pair_read_control import dist, install, path, proposal, rank, shift
from track_pair_read_serial import mark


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
