from unittest import TestCase

from research.compass_queue.overview.compass_queue import body, encode
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, words
from research.track_pair_read.overview.track_pair_read import written
from research.track_pair_read.overview.track_pair_read_serial import panel
from research.track_quorum.duet.track_quorum_duet import SMALL, appointments, decode, due, label, pack, replay_first, site
from research.track_quorum.fast.track_quorum_fast import advance
from research.track_quorum.fast.track_quorum_gate import tap


class TestDuet(TestCase):
    def test_labels(self):
        for p in (Program(("",)), Program(("0",)), Program(("10", "01"))):
            q = panel(p)
            for i in range(4):
                for h in words(4):
                    for padding in (0, 1, 120):
                        z = pack(i, h, padding)
                        self.assertEqual(decode(z), (i, h))
                        u = due(p, SMALL, z)
                        self.assertEqual(label(u//q.P), z)
                        lo = q.P << (5*len(z))
                        self.assertTrue(lo <= u < 2*lo)
                        self.assertEqual(site(p, SMALL, u), u+tap(p, SMALL.rank(i)))
                        self.assertEqual(site(p, SMALL, u-2), u-2+len(q.header))
                        self.assertEqual(site(p, SMALL, u+1), u+1+len(q.header))

    def test_west_and_east(self):
        for p in (Program(("",)), Program(("1",)), Program(("0", "1"))):
            q = panel(p)
            # The east test is checked on complete cones at the reduced
            # strobe phase. The west test uses the physical support bounds.
            for i in range(3):
                w = SMALL.tape(i)
                k = SMALL.rank(i)
                ray = tap(p, k)
                for j in range(i, 5):
                    s = body(SMALL.tape(j))+1
                    t = due(p, SMALL, pack(i, w))//q.P
                    age = 1+q.P*((s+t) % (2 << k))
                    if i < 2:
                        _, (bit,) = sample(Row(q.header), [(age, ray+age, 1)], "python")
                        self.assertEqual(bit, str(int(i == j)))
                    depth = len(q.header)-1-ray
                    self.assertEqual(advance(int(q.header, 2), (2 << depth)-1, age) >> depth,
                                     int(i == j))
                for h in words(4):
                    u = due(p, SMALL, pack(i, h))-1
                    x = site(p, SMALL, u)
                    for j in range(i+1):
                        west = -2*(q.P*(body(SMALL.tape(j))+1)+1)-u
                        east = len(q.header)-1+u
                        expected = j == i and h == w+written(p, h)
                        self.assertEqual(x == west, expected)
                        self.assertTrue(expected or x < west or x > east)

    def test_every_tick(self):
        p = Program(("",))
        row = encode(p, SMALL.tape(0), "python")
        days = list(appointments(p, SMALL, 3))
        self.assertTrue(all(t+2 < u for (t, _), (u, _) in zip(days, days[1:])))
        previous = 0
        hits = []
        for t, bit in enumerate(replay_first(p, SMALL, row, 3)):
            if previous and bit:
                hits.append(t)
            previous = bit
        self.assertEqual(hits, [due(p, SMALL, "110")])
