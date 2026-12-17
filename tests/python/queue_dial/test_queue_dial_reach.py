from itertools import product
from unittest import TestCase

from research.queue_dial.reach.queue_dial_reach import rank, replay, strip
from research.queue_dial.square.queue_dial_square import INPUTS


class DialReachTest(TestCase):
    def test_ranks(self):
        words = ["".join(w) for n in range(5) for w in product("01", repeat=n)]
        for w in words:
            for v in words:
                for k in (len(w)+1, len(w)+2, len(w)+3):
                    self.assertIn(rank(w, v, k), (k+len(v)+1, k+len(v)+2))
            self.assertEqual(rank(w, "", len(w)+3), len(w)+5)
        with self.assertRaises(ValueError):
            rank("00", "0", 2)

    def test_four_orbits(self):
        self.assertEqual(replay(), {w: 2048 for w in INPUTS})
        with self.assertRaises(ValueError):
            strip(1, 0)
