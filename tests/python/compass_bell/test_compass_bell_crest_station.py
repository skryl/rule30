"""Independent finite replays for the stationary Crest example."""
import unittest

from research.compass_bell.crest_station import compass_bell_crest_station as station
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import words
from research.watch_head.pilot.watch_head_pilot import BASE


class StationTest(unittest.TestCase):
    def test_patch(self):
        a, b = station.board("1"), station.board("10")
        self.assertEqual((len(a.left), len(a.data), len(a.right)), (155, 58, 143))
        self.assertEqual((a.left, a.start, a.right), (b.left, b.start, b.right))
        self.assertEqual([i for i in range(1, 59) if a[i] != b[i]], [48])
        _, (x,) = sample(a, [(396, 444, 154)], "python")
        _, (y,) = sample(b, [(136, 184, 154)], "python")
        self.assertEqual(x, y)

    def test_clock(self):
        program = station.TRI
        _, rays = sample(BASE, [(t, t, 11) for t in range(26)], "python")
        self.assertEqual(station.age(program, 0, "1"), 21)
        self.assertEqual(station.age(program, 0, "10"), 281)
        self.assertEqual(station.age(program, 1, "1"), 417)
        for j in range(12):
            for w in words(5):
                if not w:
                    continue
                t = station.age(program, j, w)
                pop = station.age(program, j+1, w[1:])-t
                fee, rem = divmod(pop, 2*16**j)
                self.assertEqual(rem, 0)
                self.assertIn(fee, range(1, 14))
                self.assertEqual(rays[t % 26][10], w[0])
                self.assertEqual(rays[t % 26][2] == "1", program.armed(j) and w[0] == "1")

    def test_cadence(self):
        self.assertEqual([station.beat(j) for j in range(6)], [0, 396, 472, 568, 648, 784])
        for j in range(2, 100):
            self.assertEqual(station.beat(j+3)-station.beat(j), 312)
            self.assertIn(station.beat(j+1)-station.beat(j), (80, 96, 136))

    def test_station(self):
        yes = station.replay("1", backend="python")
        no = station.replay("10", backend="python")
        self.assertEqual((yes.states_checked, no.states_checked), (37, 37))
        self.assertEqual((yes.signals, yes.first, yes.stable), ((396,), 3740, None))
        self.assertEqual((no.signals, no.first, no.stable), ((), None, 3880))
        self.assertEqual((yes.lower_mark_head, no.lower_mark_head), ("011", "111"))

    def test_single_site(self):
        for kind, t in (("lower", 2830), ("mark", 2380), ("head", 2740)):
            record = station.replay("1", kind, "python")
            self.assertEqual((record.first, record.stable), (None, t))
        record = station.replay("10", "lower", "python")
        self.assertEqual((record.first, record.stable), (3110, None))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            station.board("11")
        with self.assertRaises(ValueError):
            station.replay("10", "mark")
        with self.assertRaises(ValueError):
            station.beat(-1)
        with self.assertRaises(ValueError):
            station.age(station.TRI, -1, "")


if __name__ == "__main__":
    unittest.main()
