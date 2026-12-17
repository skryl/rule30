"""Detector at physical speed for the externally clocked counters."""

import unittest

from research.double_tape.probe_beam.double_tape_probe_beam import replay
from research.double_tape.probe_duo.double_tape_probe_duo import DEMO, replay as fast
from research.double_tape.probe_sweep.double_tape_probe_sweep import Watch
from research.general.orbits.orbits import EXE


class Beam(unittest.TestCase):
    def compare(self, program, x, y, steps, **kwargs):
        trace = replay(program, x, y, steps, **kwargs)
        reference = fast(program, x, y, steps, unedited=True)
        states = [s.before for s in reference.transfers]+[reference.final]
        self.assertEqual(len(trace.boundaries), len(states))
        for n, (point, state) in enumerate(zip(trace.boundaries, states)):
            s = point.sensor
            self.assertEqual(s.watch, Watch(state.pc, state.k, state.l))
            self.assertEqual(point.visit % s.watch.c, state.row.value)
            self.assertEqual(point.visit % 16, s.residue)
            b = x+y+n
            m = (2*b+8)*(2*b+1)
            self.assertLessEqual(point.visit, (1+13*n+2*s.west)*m)
            self.assertLessEqual(s.west, 512*m)
        for a, b in zip(trace.boundaries, trace.boundaries[1:]):
            h = b.sensor.west-a.sensor.west
            self.assertGreaterEqual(h, 0)
            self.assertLessEqual(b.visit-a.visit, (13+2*h)*a.sensor.watch.c)
        previous = None
        for t, site, _ in trace.samples:
            if previous is not None:
                self.assertGreater(t, previous[0])
                self.assertGreaterEqual(site, previous[1])
                self.assertLessEqual(site-previous[1], t-previous[0])
            previous = (t, site)
        return trace

    def test_double_rollover(self):
        t = self.compare(DEMO, 7, 1, 5)
        self.assertEqual([b.visit for b in t.boundaries], [15, 504, 872, 1703, 2135, 2648])
        self.assertEqual([b.sensor.west for b in t.boundaries], [0, 10, 11, 14, 14, 14])
        self.assertEqual(len(t.samples), 57674)

    def test_repeated_branches(self):
        p = (("decX", 1, 2), ("incY", 0), ("decY", 2, 3), ("halt",))
        t = self.compare(p, 3, 0, 13)
        self.assertEqual([b.sensor.watch.pc for b in t.boundaries],
                         [0, 1, 0, 1, 0, 1, 0, 2, 2, 2, 2, 3, 3, 3])

    def test_independent_fields(self):
        self.compare((("incX", 0),), 15, 2, 2)
        self.compare((("incY", 0),), 5, 0, 4)

    def test_auto_strip(self):
        small = replay(DEMO, 7, 1, 2, size=1)
        large = replay(DEMO, 7, 1, 2, size=48)
        self.assertEqual(small, large)

    def test_invalid(self):
        for p in ((), (("incY", 1),), (("decX", 0),), (("other",),)):
            with self.assertRaises(ValueError):
                replay(p, 0, 0, 2)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_independent_full_cone(self):
        replay(DEMO, 7, 1, 5).confirm()
