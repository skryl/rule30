from itertools import product
from unittest import TestCase

from research.compass_queue.overview.compass_queue import encode
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.track_pair_read.overview.track_pair_read_clock import clock
from research.track_pair_read.overview.track_pair_read_serial import Monitor, appointment, base
from research.track_quorum.triple.track_quorum_triple import Receiver, dates, index, position, stage


class TestTriple(TestCase):
    def test_calendar(self):
        for period in (1, 2, 16, 32, 64, 1 << 19):
            previous = -1
            for t in (*range(513), 4**37-2, 4**37-1, 4**37, (1 << 1500)-1):
                a, b, c = dates(period, t)
                self.assertTrue(previous < a < b < c < 72*period*(t+1)*(t+2))
                self.assertEqual(tuple(u % 3 for u in (a, b, c)),
                                 ((2, 1, 0), (2, 2, 2), (1, 0, 2))[t % 3])
                for u in (a, b, c):
                    self.assertEqual(index(period, u), t)
                    self.assertEqual((u-period*t) % (period << (2*stage(t))), 0)
                previous = c

    def test_all_strobe_histories(self):
        for bits in product((False, True), repeat=8):
            expected = []
            monitor = Monitor()
            sequence = [False]*(dates(1, 7)[-1]+1)
            for t, v in enumerate(bits):
                a, b, c = dates(1, t)
                sequence[a] = sequence[b] = sequence[c] = v
                if monitor.read(t, v):
                    expected.append(a)
            detector = Receiver()
            self.assertEqual([u for u, v in enumerate(sequence) if detector.read(v)], expected)

    def test_wide_coordinates(self):
        for prog in (Program(("",)), Program(("0",)), Program(("1",))):
            q = clock(prog)
            k = base(q.period, "")
            first = 3 << (2*k)
            for t in (first, appointment(k, 7, False), appointment(k, 3, True)):
                self.assertNotEqual(q.ray(t), q.blank)
                for u in dates(q.period, t):
                    self.assertEqual(position(prog, u), u+q.ray(t))
                    self.assertEqual(position(prog, u-1), u-1+q.blank)
                    self.assertEqual(position(prog, u+1), u+1+q.blank)

    def test_raw_periodic_samples(self):
        # A small stable path lets full cones reach all three copies.
        # The original Wide command dates are much larger.
        prog = Program(("",))
        q = clock(prog)
        offsets = [-2, q.blank, -2, -2, -11, q.blank]
        row = encode(prog, "1", "python")
        direct = [(q.period*t, q.period*t+j, 1) for t, j in enumerate(offsets)]
        replicas = [(u, u+j, 1) for t, j in enumerate(offsets) for u in dates(q.period, t)]
        _, raw = sample(row, direct+replicas, "python")
        self.assertEqual(raw[len(direct):], [x for x in raw[:len(direct)] for _ in range(3)])
