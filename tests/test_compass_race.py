from unittest import TestCase

from research.compass.race.compass_race import address, observe, ray, replay
from research.compass.ring import compass_ring as ring
from research.compass_queue.overview import compass_queue as queue
from research.general.rule30.rule30 import Program


class TestCompassRace(TestCase):
    def test_five(self):
        for w, expected in (("10", 1), ("00", 3), ("0", 5), ("11", 7), ("01", 9)):
            x = ring.clipped(ring.BASE, ring.P*ring.launch(0, w)+1, 96)
            _, result = observe(x, 32)
            self.assertEqual(result.opened, (32, 96, 160, 224, 288))
            self.assertEqual(result.winner, expected)
            self.assertEqual(result.pop, 32*expected)
            self.assertLess(result.confirmed, result.pop+512)

    def test_width(self):
        for w, expected in (("1", 3), ("0", 5)):
            _, e, width = replay("ring", w)
            self.assertEqual(width, 64*13*16)
            self.assertEqual(e.winner, expected)

    def test_three(self):
        for w, expected in (("", 7), ("1", 1), ("0", 3), ("001", 3), ("11", 1)):
            _, e, width = replay("queue", w)
            self.assertEqual(width, 64*queue.launch(3, w[1:]))
            self.assertEqual(e.winner, expected)
            self.assertLess(e.confirmed, e.pop+256)

    def test_restart(self):
        x = queue.encode(Program(("",)), "10")
        _, a = observe(x, 32, mode="queue", stop=2)
        _, b = observe(x, 256, base=a.pop, begin=a.confirmed+1, mode="queue", stop=2)
        self.assertEqual((a.winner, b.winner), (1, 3))
        self.assertLess(a.confirmed, b.opened[0])
        self.assertGreater(a.confirmed, a.pop)

    def test_transport(self):
        for a in (0, 1, 125, 941):
            for d in (0, 1, 2, 13, 30, 8119):
                p, r = ray(a, a+d), 6+a+d
                for j in (15, 69, 85, 119, 142):
                    i = address(p, r, j)
                    self.assertTrue(r < i <= r+143)
                    self.assertEqual((i-r-1+110*d) % 143, (j-7) % 143)

    def test_malformed(self):
        with self.assertRaises(ValueError):
            observe(ring.BASE, 32, begin=33)
        with self.assertRaises(ValueError):
            replay("ring", "")
