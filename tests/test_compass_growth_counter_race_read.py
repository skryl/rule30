import unittest

from research.compass_growth.counter_race.compass_growth_counter_race import MACHINE
from research.compass_growth.counter_race_read.compass_growth_counter_race_read import read, replay
from research.two_ray.overview.two_ray import State


class RaceRead(unittest.TestCase):
    def test_all_labels(self):
        for x in range(3):
            for y in range(4):
                states = replay(x, y, "python")
                self.assertEqual(states[0][1].state, State(0, x, y))
                for (_, a), (_, b) in zip(states, states[1:]):
                    self.assertEqual(a.state.step(MACHINE), b.state)
                t, final = states[-1]
                if x < y:
                    self.assertEqual((t, final.state), (286*x+55, State(2, 0, y-x-1)))
                    self.assertEqual((final.low, final.high), (11, 143*(y-x)-13))
                else:
                    self.assertEqual((t, final.state), (286*y+26, State(3, x-y, 0)))
                    self.assertEqual((final.low, final.high), (-18-286*(x-y), 1))

    def test_motion(self):
        a, b, c = [r for _, r in replay(1, 2, "python")[:3]]
        self.assertEqual((b.low-a.low, b.high-a.high), (26, -13))
        self.assertEqual((c.low-b.low, c.high-b.high), (260, -130))
        self.assertEqual(a.radius, 330)

    def test_input(self):
        with self.assertRaises(ValueError):
            read(lambda _: 0, -1)
