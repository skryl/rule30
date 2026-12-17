import unittest

from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row
from research.watch_head.pilot import watch_head_pilot as p


class Pilot(unittest.TestCase):
    def test_all_thirteen(self):
        self.assertEqual(p.replay(0, 38)[1], list(range(13))*3)
        self.assertEqual(p.replay(10, 5)[1], [10, 11, 12, 0, 1, 2])

    def test_lower_drive(self):
        for s in (0, 1, 6, 12, 18):
            p.compare(s, 128)
        self.assertTrue(p.compare(0, 19, 27, 'python'))

    def test_project(self):
        for s in (0, 1, 2, 7, 13):
            x = p.project(p.seed(s))
            t = 32*s+1
            _, (raw,) = sample(p.FLAT, [(t, -t, 2*t+32)])
            self.assertEqual(raw, cone(x, -2*t, 32))

    def test_background(self):
        for s in range(14):
            x = p.seed(s)
            self.assertEqual((x.left, x.right), ('0', p.TAIL))
            self.assertEqual(len(x.right), 143)
            self.assertEqual(x.start, -2*(32*s+1))
            self.assertEqual(len(x.data)+x.start, p.stop(s))
            self.assertEqual(cone(x, 0, 300), cone(p.panel(s), 0, 300))
            self.assertEqual(x[x.start], 1)
            self.assertEqual(x[x.start-1], 0)

    def test_rotation(self):
        targets = [(t, 7+t, 143) for t in range(27)]
        _, panels = sample(p.BASE, targets)
        for t, raw in enumerate(panels):
            self.assertEqual(raw, cone(p.BASE, 7+110*t, 7+110*t+143))

    def test_serial(self):
        self.assertEqual(sorted(p.delay(i) for i in range(13)), list(range(0, 25, 2)))
        self.assertEqual([p.panel(s)[2] for s in range(13)], [1]+[0]*12)
        self.assertEqual(len(set(p.PINS)), 13)
        for s in range(13):
            r = p.panel(10**100+s)
            self.assertEqual(p.marker(r), (10**100+s) % 13)
            self.assertEqual(sum(p.held(r)), 1)
            self.assertTrue(p.held(r)[p.marker(r)])

    def test_twelve_entries(self):
        phases = [pow(2, 7*j, 13) for j in range(12)]
        self.assertEqual(sorted(phases), list(range(1, 13)))
        for j in range(36):
            for h in (0, 1, 1001):
                phase = (13*h+1) << (7*j)
                self.assertEqual(p.marker(p.panel(phase)), phases[j % 12])

    def test_short_pop(self):
        for symbol in (78, 104):
            x = p.seed(symbol+1)
            duration = p.P*(127-symbol)
            _, (next_row,) = sample(x, [(duration, duration, 150)])
            self.assertEqual(next_row, cone(p.panel(128), 0, 150))
            self.assertEqual(p.marker(x), 1)
            self.assertEqual(p.marker(Row(next_row)), 11)

    def test_reference(self):
        self.assertEqual(p.replay(2, 3, 'python')[1], p.replay(2, 3)[1])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            p.seed(-1)
        with self.assertRaises(ValueError):
            p.panel(-1)
        with self.assertRaises(ValueError):
            p.replay(0, -1)
        with self.assertRaises(ValueError):
            p.compare(1, 2, 0)


if __name__ == '__main__':
    unittest.main()
