from unittest import TestCase

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row
from research.track_pair_read.overview.track_pair_read_serial import panel
from research.track_quorum.fast.track_quorum_gate import date, position, replay, tap, width


class TestPhaseGate(TestCase):
    def test_dates(self):
        for p in (1, 32, 64, 1 << 19):
            for n in (*range(8), 100, 500):
                size = 1 << (n+1)
                for r in (0, 1, size-1, size, 3*size+1):
                    previous = -1
                    for i in range(n+1):
                        u = date(p, n, r, i)
                        self.assertLess(previous, u)
                        self.assertEqual(u//(3*width(p, n)), i)
                        self.assertEqual(u % 3, 1 if i == n else 2)
                        self.assertEqual((u+p*r) % (p*size), p*(size//2 if i == n else 0))
                        previous = u
                    self.assertLess(previous, 48*p*size*(n+1))

    def test_all_inputs(self):
        p = Program(("",))
        q = panel(p)
        for n in range(3):
            for r in range(1 << (n+1)):
                end = date(q.P, n, r, n)
                for i in range(n+1):
                    u = date(q.P, n, r, i)
                    self.assertEqual(position(p, n, r, u), u+tap(p, i))
                    self.assertEqual(position(p, n, r, u+1), u+1+len(q.header))
                for s in range(1 << (n+1)):
                    # Include a full extra wrap on both arguments.
                    bits = replay(p, n, r+8, s+8)
                    self.assertEqual([u for u, (_, fire) in enumerate(bits) if fire],
                                     [end] if r == s else [])

    def test_unclipped_cones(self):
        p = Program(("",))
        q = panel(p)
        row = Row(q.header)
        s = 3
        launch = 1+s*q.P
        dates = [date(q.P, 1, 1, i) for i in range(2)]
        probes = [(launch+u, launch+position(p, 1, 1, u), 1) for u in dates]
        _, expected = sample(row, probes, "python")
        bits = replay(p, 1, 1, s)
        self.assertEqual([bit for u, (bit, _) in enumerate(bits) if u in dates],
                         [v == "1" for v in expected])
