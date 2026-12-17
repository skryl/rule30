from unittest import TestCase

from research.compass_queue.station.compass_queue_station import COPY, PANEL, Request, bare, evolve, launch, rise


class TestCompassQueueStation(TestCase):
    def test_example(self):
        q = Request()
        self.assertEqual((q.k, q.ray, q.rise, q.capture), (5, -21, 2, 5824))
        self.assertEqual(q.inspect(1), [(1600, 1), (3648, 0), (5696, 1), (5824, 0)])
        self.assertEqual(q.inspect(0), [(5824, 1)])

    def test_panel(self):
        for k in range(1, 9):
            for d in range(k+1):
                delta = rise(d, k)
                self.assertTrue(1 << d <= delta <= 1 << k)
                self.assertEqual(delta % (1 << d), 0)
                x = bare(k)
                for i in range(0, delta+1, 1 << d):
                    self.assertEqual(x & 1, int(i == delta))
                    x = evolve(x, PANEL.P << d)

    def test_slots(self):
        for a, b, r in ((0, 1, 0), (0, 0, 1), (1, 0, 0), (1, 1, 0), (0, 0, 2)):
            q = Request(a, b, r)
            self.assertEqual(launch(0, q.tape(1))-launch(0, q.tape(0)), 2 << (3*a))
            for v in (0, 1):
                values = q.inspect(v)
                self.assertEqual(values[-1], (q.capture, 1-v))
                states = list(COPY.states(q.tape(v), a+b+1+r))
                self.assertEqual(states[-1][1], "1" if v else "")

    def test_reader(self):
        pair = [Request().history(i) for i in (0, 1)]
        for r in pair:
            self.assertEqual(r.origin(0)+1+r.depth, 51326)
            self.assertEqual(r.deadline(0)+1, 134155)
        self.assertNotEqual(pair[0].history, pair[1].history)

    def test_malformed(self):
        with self.assertRaises(ValueError):
            Request(repeats=-1)
        with self.assertRaises(ValueError):
            Request().tape(2)
        with self.assertRaises(ValueError):
            rise(4, 2)
