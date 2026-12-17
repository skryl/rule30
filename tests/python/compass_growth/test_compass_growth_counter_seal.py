import unittest

from research.compass_growth.counter_seal.compass_growth_counter_seal import (
    MACHINE, PIVOTS, layout, patch, replay, scan, span,
)
from research.general.orbits.orbits import EXE, sample
from research.two_ray.overview.two_ray import State, distances


class TestSeal(unittest.TestCase):
    def test_first_calibrations(self):
        self.assertEqual(PIVOTS[:19], distances(19))

    def test_shared_deadline_both_orders(self):
        for x in range(2):
            for y in range(x, 9):
                with self.subTest(x=x, y=y):
                    a, b = layout(x, y), layout(y, x)
                    self.assertEqual((a.pivot, a.tick, a.mark), (b.pivot, b.tick, b.mark))
                    self.assertEqual(a.start+x, b.start+y)
                    self.assertEqual(a.mark, 2*(x+1))
                    for d in (a, b):
                        self.assertLessEqual(d.start, d.tick)
                        self.assertEqual(d.arrival, d.tick+1+26*(d.station+1))
                        for t in (0, 1, d.tick//2, d.tick-1, d.tick, d.tick+1):
                            self.assertEqual(span(d.pos(t)), 2*(d.start+t))

    def test_source_and_ordinary_gates(self):
        for n in range(2):
            for x, y in ((n, n), (n, n+1), (n+1, n), (7, n), (n, 7)):
                with self.subTest(x=x, y=y):
                    r = replay(x, y, "python")
                    d = r.layout
                    c = State(0, x+1, y+1)
                    tick = 1
                    self.assertEqual(len(r.visits), 2*n+3)
                    for g in r.visits:
                        self.assertEqual((g.tick, g.read.table), (tick, MACHINE))
                        self.assertEqual(g.right, d.pos(tick))
                        self.assertEqual(scan(g.right, g.post), (g.read, g.rest))
                        self.assertEqual(g.read.gate.state, c)
                        self.assertEqual(g.read.gate.target, c.step(MACHINE))
                        self.assertEqual(g.pre[0], "0")
                        self.assertEqual(g.post[0], str(int(g.pre[1:3] != "00")))
                        self.assertEqual(g.read.gate.bit, int(g.post[0]))
                        self.assertGreater(g.rest, 0)
                        c = c.step(MACHINE)
                        tick += 1+g.rest
                    last = r.visits[-1]
                    self.assertEqual(last.read.gate.state, State(0, max(x-y, 0), max(y-x, 0)))
                    self.assertEqual((last.tick, last.right+last.read.gate.port),
                                     (d.tick, d.target+1))
                    self.assertEqual(c.pc, int(y < x))
                    self.assertEqual(c.step(MACHINE).pc, 2 if y < x else 0)
                    self.assertEqual(r.alternative.gate.state, last.read.gate.state)
                    self.assertEqual(r.alternative.gate.target.pc, 1-c.pc)

    def test_literal_cone_and_independent_interventions(self):
        for x, y in ((0, 0), (2, 1), (1, 2), (1, 1), (7, 0)):
            r = replay(x, y, "python")
            gate = r.visits[-1]
            z = patch(gate.pre)
            self.assertEqual(z.start, -30)
            self.assertEqual(z.data[43:], gate.pre)
            probes = [(1, 12, len(gate.post)+2), (2, 6, 8)]
            _, (first, second) = sample(z, probes, "python")
            self.assertEqual(first, "00"+gate.post)
            self.assertEqual(second, "0000110"+gate.post[0])
            self.assertEqual(r.first, 26 if x > y else None)
            self.assertEqual((r.reversed_x, r.reversed_y),
                             (None, None) if x > y else (26, 26))

    def test_validation(self):
        for a, b in ((-1, 0), (0, -1), (20, 30)):
            with self.assertRaises(ValueError):
                replay(a, b, "python")
        with self.assertRaises(ValueError):
            span(-1)

    @unittest.skipUnless(EXE.is_file(), "needs make orbit_fast")
    def test_native(self):
        for x, y in ((1, 0), (0, 1), (1, 1), (2, 1)):
            self.assertEqual(replay(x, y), replay(x, y, "python"))
