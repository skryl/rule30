from unittest import TestCase

from research.compass.beam.compass_beam import monitor, radius, replay, span
from research.compass.ring.compass_ring import body, launch
from research.compass.shuttle.compass_shuttle import half
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Program
from research.watch_head.pilot.watch_head_pilot import P, seed


class TestCompassBeam(TestCase):
    def test_front(self):
        x = seed(7)
        upper = cone(x, 6, 150)
        for d in (0, 1, 7, 20, 142, 143, 311):
            station = 6+d
            _, rows = sample(x, [(t, station, 144) for t in range(d+1)])
            self.assertTrue(all(y[0] == y[-1] for y in rows[:-1]))
            self.assertNotEqual(rows[-1][0], rows[-1][-1])
            self.assertEqual(monitor(upper, 0, station), d)
            self.assertEqual(monitor(upper, 51, station+51), d+51)

    def test_edges(self):
        for s, tick in ((0, 0), (5, 7), (19, 32), (104, 57), (201, 73)):
            a, b, w = span(seed(s), 0, tick, 0)
            self.assertEqual(a, -2*(P*s+1)-tick)
            self.assertEqual(b, 6+tick)
            self.assertEqual(w, 64*s+2*tick)

    def test_fresh(self):
        _, events = replay(Program(("0", "", "")), "1", steps=3)
        self.assertEqual([e.head.bit for e in events], ["1", "0", None])
        self.assertEqual([e.end for e in events], [97376, 99936, 99936])
        self.assertEqual(events[0].station, 97382)
        self.assertEqual(events[0].span, 13312)
        self.assertTrue(all(e.station is None for e in events[1:]))

    def test_stations(self):
        for j in (0, 1, 12, 98):
            for v in ("0", "1", "0101", "1111010"):
                w = 64*launch(j, "")
                self.assertEqual((body(v)-12)*(w//26), P*(launch(j, v)-launch(j, "")))
                for t in ("0", "1", "0010", "11111111"):
                    k = j+len(t)-1
                    w = 64*launch(k+1, "")
                    self.assertEqual(w, radius(k)-8)
                    a = P*(launch(k+1, "")-launch(j, t))
                    d = half(v)*(w//208)
                    self.assertTrue(0 < a < d)
                    self.assertEqual(d, P*(launch(j, t+v)-launch(j, t)))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            radius(-1)
        with self.assertRaises(ValueError):
            monitor("11", 0, 7)
        with self.assertRaises(ValueError):
            monitor("1"*144, 10, 15)
        with self.assertRaises(ValueError):
            replay(Program(("", "", "")), "", steps=0)
