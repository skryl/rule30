from itertools import product
from unittest import TestCase

from research.hidden_tile.mast.hidden_tile_mast import LOCKS, SIGNAL, covers, encode, wall
from research.general.orbits.orbits import sample


class Mast(TestCase):
    def test_exterior(self):
        cell = encode(0, 0, 0)
        self.assertEqual((cell.start, len(cell.data), len(cell.left)), (-1, 83, 728))
        self.assertEqual("".join(str(cell[-i]) for i in range(1, 3001)), f"{wall(3000):03000b}")
        with self.assertRaises(ValueError):
            encode(0, 2, 0)
        self.assertEqual(len({encode(*bits).data[:25] for bits in product(range(2), repeat=3)}), 1)
        self.assertTrue(covers(0))
        self.assertTrue(covers(1))

    def check_run(self, retry, a, b, lock, hot, flip=None):
        row = encode(retry, a, b)
        mark = f"{SIGNAL:019b}"[::-1]
        _, rows = sample(row, ((t, 0, 24) for t in range(lock+84)), flip=flip)
        hits = [t for t, word in enumerate(rows) if word[5:] == mark]
        self.assertEqual(hits, list(range(lock+9, lock+84, 14)) if hot else [])
        self.assertEqual([int(word[0]) for word in rows[lock::14]], [hot]*6)

    def test_stored_bits(self):
        for retry, a, b in product(range(2), repeat=3):
            self.check_run(retry, a, b, LOCKS[retry][2*a+b], b | (retry & a))

    def test_single_cell_interventions(self):
        for retry, a in ((0, 0), (0, 1), (1, 0)):
            self.check_run(retry, a, 1, (322, 588)[a], 0, ((6, 2)[a], (72, 71)[a]))
            self.check_run(retry, a, 1, (4298, 4256)[a], 0, ((790, 786)[a], 849))
        for b in range(2):
            self.check_run(1, 1, b, (364, 1078)[b], 0, (0, 77))
