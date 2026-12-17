import unittest

from research.compass_queue.overview.compass_queue import encode
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.track_flag.cluster.track_flag_cluster import (
    address, appointments, clock, group, logs, query, relative, split,
)
from research.track_flag.recall.track_flag_recall import date, scheduled
from research.track_flag.slate.track_flag_slate import log2, span, ticket
from research.track_pair_read.overview.track_pair_read_serial import panel


class ClusterTest(unittest.TestCase):
    def test_shift_of_physical_suffix(self):
        p = Program(("001",))
        q = panel(p)
        row = encode(p, "1")
        for depth in range(4):
            shift = q.P << depth
            ticks = [0, 1, 2, 3, 10, 123]
            _, trace = sample(row, [(t, t-depth-2, 20)
                                    for t in ticks+[shift+j for j in ticks]])
            self.assertEqual(trace[:len(ticks)], trace[len(ticks):])

    def test_dormant(self):
        p = Program(("001",))
        for m in (0, 1, 3, 10):
            for t in (0, 1, 31, 2**1234, 2**100000):
                self.assertEqual(clock(0, m, t), (1, 0))
                self.assertEqual(address(0, m, t), t-30)
                self.assertFalse(query(p, m, t, lambda _: self.fail("unexpected read")))
        with self.assertRaises(ValueError):
            clock(4, 1, -1)

    def test_relative_clock(self):
        # Work relative to the first tick of a group. Its whole useful
        # portion fits below the first iterated length of that timestamp.
        for k in (1, 2, 4, 16, 64):
            for b in (0, 7, 12):
                stride = 1 << (b+48*k)
                limit = 1 << (b+64*k)
                self.assertLessEqual(k*stride, limit)
                self.assertEqual(log2(limit >> b) >> 6, k)
                for e in range(k, 2*k):
                    r = (e-k)*stride
                    self.assertEqual(group(e), k)
                    self.assertEqual(split(b, k, r), (e, 0))
                    self.assertEqual(split(b, k, r+stride-1), (e, stride-1))
                    end = relative(b, e, stride-1)
                    self.assertEqual(end, relative(b, e+1, 0))

    def test_lookbacks(self):
        # Artificial unit strobe. Keep the million-bit local timestamps,
        # and represent the common absolute group start by its logarithm.
        b, k = 0, 1 << 16
        limit = 1 << (b+64*k)
        last = k+15
        u = date(b, last)+span(last)+6
        self.assertEqual(scheduled(b, u), last)
        self.assertEqual(ticket(last)[2], 15)
        previous = limit
        for j in range(k, last+1):
            old, past = appointments(b, last, u, j)
            self.assertLess(old, previous)
            self.assertGreaterEqual(past, 0)
            self.assertEqual(old-past, span(j)+10)
            previous = past
            elapsed = ((last-k) << (b+48*k))+u-old
            self.assertEqual(split(b, k, elapsed), (j, date(b, j)-4))
            start = date(b, j)
            for delta in (-4, -3, 0, span(j)+1, span(j)+6, span(j)+15):
                a = relative(b, j, start+delta)
                z = relative(b, j, start+delta+1)
                self.assertIn(a-z, (0, 1))
        self.assertEqual(previous, 0)
        with self.assertRaises(ValueError):
            appointments(b, last, u, k-1)

    def test_startup_bound(self):
        for m in range(5):
            for r in range(300):
                t = r+logs(m+1, r)
                for u in (t, t+1, 2*t, t*t):
                    self.assertLessEqual(logs(m+1, u), u-r+1)
