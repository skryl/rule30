import itertools
import unittest

from research.general.sequencer import sequencer


class Sequencer(unittest.TestCase):
    def test_every_state(self):
        for initial in itertools.product(range(2), repeat=4):
            rows = list(sequencer.run(initial, rounds=32))
            self.assertEqual(len({row[1] for row in rows[:16]}), 16)
            self.assertEqual([r[1:] for r in rows[:17]], [r[1:] for r in rows[16:]])
            for _, state, _, _ in sequencer.run(initial, 0):
                self.assertEqual(state[:2], initial[:2])

    def test_data_and_readers(self):
        for c, d, n in itertools.product(range(2), range(2), (0, 1, 4)):
            idle = (0, 0, c, d)
            self.assertEqual(list(sequencer.run(idle))[4][1], (0, 0, 1-c, d ^ c))
            t, x, y = sequencer.compare(c, d, n)
            self.assertEqual(t, n*32+6)
            self.assertEqual(int(x, 2) ^ int(y, 2), 0b111000000)
