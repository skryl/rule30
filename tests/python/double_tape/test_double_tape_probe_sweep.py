"""One chronological input stream, bounded by the sweep itinerary."""

import unittest

from research.double_tape.probe_duo.double_tape_probe_duo import DEMO, replay as fast
from research.double_tape.probe_sweep.double_tape_probe_sweep import (
    Orbit, Watch, block, head, listen, pulse, replay, respond,
)
from research.general.orbits.orbits import EXE


class Sweep(unittest.TestCase):
    def compare(self, program, x, y, steps):
        trace, row = replay(program, x, y, steps)
        reference = fast(program, x, y, steps, unedited=True)
        self.assertEqual(len(trace), steps+1)
        for b, r in zip(trace, [s.before for s in reference.transfers]+[reference.final]):
            self.assertEqual(b.watch, Watch(r.pc, r.k, r.l))
            c = b.watch.c
            self.assertEqual(b.visit % c, r.row.value)
        for a, b in zip(trace, trace[1:]):
            w = 2*a.watch.c
            d = b.visit-a.visit-w*block(w)
            self.assertGreaterEqual(d, w)
            self.assertLessEqual(d, 9*a.watch.c)
        for a, b in zip(row.samples, row.samples[1:]):
            self.assertLess(a.visit, b.visit)
            self.assertLessEqual(abs(a.ray-b.ray), b.visit-a.visit)
        return trace, row

    def test_rollovers(self):
        trace, row = self.compare(DEMO, 7, 1, 5)
        self.assertEqual(trace[-1].visit, 1700330392)
        self.assertEqual(len(row.samples), 1076)
        self.assertEqual(max(s.period for s in row.samples), 128)

    def test_loop(self):
        p = (("decX", 1, 2), ("incY", 0), ("decY", 2, 3), ("halt",))
        trace, _ = self.compare(p, 5, 0, 20)
        self.assertEqual(trace[-1].watch.pc, 3)
        self.assertEqual(trace[-1].visit % trace[-1].watch.c, 0)

    def test_head(self):
        w = 16
        self.assertEqual(head(w, 0), -3)
        self.assertEqual(head(w, block(w)), -3)
        for t in range(block(w)+1):
            self.assertLessEqual(abs(head(w, t+1)-head(w, t)), 1)
        for t in (0, w, 3*w):
            self.assertEqual(head(w, t), -3-t//w)
        for i in (0, 19, 256*w-1):
            t = (4+i)*w
            self.assertEqual(head(w, t), -7-i)
            self.assertEqual(head(w, t+w//2), -7-i)

    def test_all_small_phases(self):
        for w in (8, 16, 32, 64):
            for n in range(w):
                read = Orbit().window(n, w)
                self.assertEqual(pulse(w, read), n == 0)
                self.assertEqual(listen(w, read), (-n) % w)

    def test_exogenous_stream_controls_branch(self):
        # Keep the instruction and every observer register fixed, vary the input stream.
        u = Watch(0, 0, 1)
        i = ("decY", 1, 2)
        zero, _ = respond(u, i, Orbit().window(7, 32))
        nonzero, _ = respond(u, i, Orbit().window(8, 32))
        self.assertEqual((zero.pc, nonzero.pc), (2, 1))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_physical_certificates(self):
        _, row = self.compare(DEMO, 7, 1, 5)
        row.confirm()
