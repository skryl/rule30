import unittest
from itertools import product

from research.collision.dot import collision_dot
from research.collision.memory import collision_memory
from research.general.trit_latch import trit_latch


class StationaryPrograms(unittest.TestCase):
    def test_read_first(self):
        for bits in product((0, 1), repeat=6):
            data = bits[:2]
            pairs = list(zip(bits[2:4], bits[4:]))
            want = next(((12+1248*i, data[i]) for i, pair in enumerate(pairs) if pair == (1, 1)), None)
            self.assertEqual(collision_memory.lookup(data, pairs), want)

    def test_use_count(self):
        pairs = [(1, 1), (0, 1), (1, 1)]
        for bit in (0, 1):
            self.assertEqual(collision_dot.lookup([0, 0, bit, 0], pairs), (53064, bit))

    def test_three_state_alarm(self):
        for initial, target in product(range(3), repeat=2):
            for commands in ((), ("swap01",), ("swap01", "swap12", "merge")):
                outcome = trit_latch.replay(commands, initial, [target], 4)
                t = 216*(len(commands)+len(outcome["classifier"])) + 21
                self.assertEqual(outcome["hits"], list(range(t, t+85, 17)) if
                                 outcome["final_state"] == target else [])
