import unittest

from research.general.rule30.rule30 import Program, words
from research.track_pair_read.overview.track_pair_read import plan
from research.track_pair_read.overview.track_pair_read_clock import clock
from research.track_pair_read.overview.track_pair_read_serial import base, proposal
from research.track_pair_read.overview.track_pair_read_short import appointment
from research.track_pair_read.overview.track_pair_read_stretch import bits, budget, deadline, decode, path, ray, time


class StretchTest(unittest.TestCase):
    def test_dilation(self):
        p = Program(("1",))
        active = {}
        for u in range(1024):
            t = time(p, u)
            self.assertEqual(t%3, u%3)
            self.assertEqual(decode(p, t), u)
            if u:
                self.assertGreater(t, time(p, u-1))
            active[t] = u
        for t in range(time(p, 1023)+1):
            self.assertEqual(decode(p, t), active.get(t))

    def test_domains(self):
        for f in (bits, time, decode, ray, path, deadline):
            with self.assertRaises(ValueError):
                f(Program(("",)), -1)

    def test_addresses(self):
        for p in (Program(("",)), Program(("1", "0")), Program(("0",)*8)):
            c = clock(p)
            for z in words(4):
                b = base(c.period, z)
                w = len(z)
                first = (144*b) << (4*w)
                self.assertEqual(ray(p, time(p, first)), -2)
                h = proposal(z)
                wait, level = plan(p, h)
                for i in (0, 2, (8*c.period << level)-1):
                    for a in (False, True):
                        d = wait//c.period + ((3 if a else 7) << level)
                        u = appointment(w, b+i, d, a)
                        t = time(p, u)
                        self.assertEqual((t-d) % (8 << level), 0)
                        self.assertEqual(decode(p, t), u)
                        self.assertGreaterEqual(t.bit_length()-1,
                                                u.bit_length()+4+budget(c, len(h)))
                        self.assertEqual(path(p, c.period*t), c.period*t-3-i)
                        self.assertEqual(ray(p, t-1), c.blank)
                        self.assertEqual(ray(p, t+1), c.blank)
                        self.assertLess(t*c.period, deadline(p, max(0, w-1)))
                        if w >= 2:
                            self.assertGreaterEqual(t*c.period, deadline(p, w-2))
