import unittest

from research.compass_queue.flare_rejoin import compass_queue_flare_rejoin as rejoin
from research.compass_queue.overview.compass_queue import launch
from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import words


class Rejoin(unittest.TestCase):
    def test_transfer(self):
        rejoin.check_clocks()
        self.assertEqual(rejoin.contact(0) ^ rejoin.contact(1), 1 << 17)
        neg, pos = map(rejoin.layout, rejoin.INPUT)
        self.assertEqual((neg.pin, pos.pin), (338822, 338822))
        self.assertEqual((neg.opening, pos.opening), (37014, 39090))
        self.assertEqual((neg.positive_alarm, pos.positive_alarm), (714655, 716731))
        self.assertEqual((pos.pin-neg.pin, pos.opening-neg.opening), (0, 2076))

    def test_schedule(self):
        for word in words(5):
            g = rejoin.layout(word)
            states = list(rejoin.PROGRAM.states(word, 3))
            marked = len(states) == 4 and states[-1][1].startswith("1")
            if len(word) >= 3:
                self.assertEqual(g.opening, 2*(launch(9, states[-1][1])-launch(0, word)))
                other = rejoin.layout(word[:3]+"0"*(len(word)-3))
                self.assertEqual((g.start, g.pin, g.opening),
                                 (other.start, other.pin, other.opening))
            self.assertEqual(evolve(g.top, g.opening % 4096), rejoin.contact(marked) >> 17)
            self.assertGreaterEqual(3*g.addr, 26*g.opening+50)
            self.assertEqual((37+g.start-g.addr-39*g.opening) % 143, 47)

    def test_inverse(self):
        # A small window exercises both boundary pairs and the western exterior.
        for b in (0, 1):
            t, pin = 23, 400
            start = 2-(37+2-(pin-17)-39*t-47) % 143
            top = evolve(rejoin.contact(b) >> 17, 4096-t)
            g = rejoin.Layout(t, pin, start, top, 0)
            row = rejoin.encode(g)
            begin = start-t-143
            _, (value,) = sample(row, [(t, begin, pin+25-begin)], "python")
            self.assertEqual(value, rejoin.lower(g, begin)+f"{rejoin.contact(b) >> 17:025b}"[::-1])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            rejoin.layout("2")
        with self.assertRaises(ValueError):
            rejoin.layout("011", -1)
