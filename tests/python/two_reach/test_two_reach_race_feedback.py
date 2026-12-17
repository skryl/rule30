import unittest
from itertools import product

from research.general.branches.branch import INVERSE_EXE
from research.double.live_grid.double_live_grid import Instruction as I, State
from research.double_relay.guard.double_relay_guard import _dense
from research.general.orbits.orbits import EXE, sample
from research.two_feedback.five.two_feedback_five import PACKETS
from research.two.five_rearm.two_five_rearm import launch
from research.two_reach.race.two_reach_race import Job
from research.two_reach.race_feedback import two_reach_race_feedback as fb


FAST = INVERSE_EXE.is_file() and EXE.is_file()


def job(kind):
    return Job((I(kind),), State(0, 0, 0), 1)


class FeedbackTest(unittest.TestCase):
    def test_all_tables(self):
        x = job("halt")
        for mask, tied in product(range(16), range(2)):
            y = x if tied else job("incY")
            commands = fb.circuit(x, y, 0, mask)
            t, site = 13*len(commands), 2-6*len(commands)
            tape = fb.preload(commands, "101101")
            for q in (0, 1):
                probes = [(t-130, site+58, 8), (t, site, 1), (t+3, site-7, 8)]
                row = launch(tape, q, "001101")
                _, (packet, gate, tail) = sample(row, probes)
                self.assertEqual(int(packet[::-1], 2), PACKETS[2*q+tied])
                self.assertEqual(int(gate), mask >> (2*q+tied) & 1)
                self.assertEqual(tail, "101101"+str(1-int(gate))+"1")
                _, (_, _, altered) = sample(row, probes, flip=(t, site))
                self.assertEqual(altered, "101101"+gate+"1")

    def test_geometry(self):
        x = job("halt")
        for size in (1, 2, 4, 150, 1000000):
            w = fb.build(x, x, 1, length=size, a=27, b=120)
            u = fb.build(job("incY"), x, 1, 12, length=size, a=16, b=93)
            self.assertEqual((u.period, u.date, u.site), (w.period, w.date, w.site))
            self.assertGreaterEqual(w.pad, 0)
            if w.loop.b.count:
                self.assertLess(w.pad, 12928)
            a, b = w.loop.a, w.loop.b
            self.assertEqual(w.date+3+a.ticks+b.ticks+82+820*size+w.pad, w.period)
            self.assertEqual(19*w.turns+2+a.cells+b.cells+144+940*size+2*w.pad, w.period)
        commands = fb.circuit(x, x, 0, 3)
        self.assertEqual(fb.preload(commands, "", "python"), _dense(commands, "00", "python"))
        with self.assertRaises(ValueError):
            fb.build(x, x, 1, 16)
        with self.assertRaises(ValueError):
            fb.build(x, x, 1, length=0)

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_packet_edit_and_reentry(self):
        x = job("halt")
        w = fb.build(x, x, 0, length=2)
        self.assertEqual((w.period, w.date, w.site), (15232, 1404, -646))
        self.assertTrue(fb.program(w, 3).endswith(fb.program(w, 2)))
        normal = fb.replay(w, 0, 3, right="0110101")
        edited = fb.replay(w, 0, 3, flip=0, right="0110101")
        self.assertEqual([r.gate for r in normal], [1, 0, 1])
        self.assertEqual([r.gate for r in edited], [1, 1, 0])
        self.assertEqual([r.counts for r in normal], [(1, 2), (0, 0), (1, 2)])
        self.assertEqual([r.counts for r in edited], [(0, 0), (1, 2), (0, 0)])
        for a, b in zip(normal, edited):
            self.assertNotEqual(a.low, b.low)
            self.assertNotEqual(a.high, b.high)
            self.assertNotEqual(a.outgoing, b.outgoing)

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_unbounded_motion_selective_edit(self):
        x = job("halt")
        for y, tie in ((x, 1), (job("incY"), 0)):
            for a in (0, 5):
                w = fb.build(x, y, 0, 10, a=a)
                row = fb.growing(w, 0)
                self.assertEqual((row.start, len(row.data), len(row.left), row.right),
                                 (-fb.span(w), fb.span(w)+2, 101, "0"))
                for flip in (False, True):
                    expected = (tie ^ flip) and a == 0
                    self.assertEqual(fb.growth(w, 0, 12, flip=flip),
                                     tuple(expected*j for j in range(1, 13)))

    @unittest.skipUnless(FAST, "build orbit_fast and preload_fast")
    def test_conditional_arithmetic(self):
        for a, b in ((0, 82), (32, 16), (0, 0)):
            x = job("halt")
            y = job("incX")
            w = fb.build(x, y, 1, a=a, b=b, length=2)
            low, high = 4**(w.loop.a.k+1), 4**(w.loop.b.k+1)
            for q in range(2):
                r, = fb.replay(w, q, 1)
                self.assertEqual(r.coincidence, 0)
                self.assertEqual(r.request, q)
                self.assertEqual(r.low+low*r.high+r.request, a+low*b+low*high*r.outgoing)
                self.assertEqual(r.counts, (r.borrow, 2*r.borrow))
                self.assertEqual(r.zero, 1-r.borrow)
