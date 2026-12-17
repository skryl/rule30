import itertools
import unittest

from research.forward_loom_bobbin.depth.forward_loom_bobbin_depth import literal
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import SOURCE
from research.forward_loom_bobbin.meet.forward_loom_bobbin_meet import FLAG, edited, finish, replay, seed


class FirstContactTests(unittest.TestCase):
    def test_cutoff_independent(self):
        for i, j in itertools.product(range(5), repeat=2):
            r = replay(i, j)
            self.assertEqual(r.end is not None, i == j)
            self.assertLess(r.contact, r.date)
        with self.assertRaises(ValueError):
            seed(2, -1)

    def test_first_writes(self):
        self.assertEqual(replay(5, 5), (17991, 50660, 50715, 50729))
        for a, b in ((5, 6), (6, 5)):
            self.assertEqual(replay(a, b), (21591, 62040, 62150, None))

    def test_every_flag_edit(self):
        self.assertEqual(finish(FLAG), 14)
        for r in range(13):
            w = edited(r)
            self.assertEqual(len(w), 13)
            self.assertEqual([j for j in range(13) if w[j] != FLAG[j]], [r])
            self.assertEqual(finish(w) is not None, r in (0, 3, 5, 8))
        with self.assertRaises(ValueError):
            edited(13)

    def test_commands(self):
        for i, j in ((1, 1), (1, 0), (0, 1)):
            u = seed(i, j)
            boundaries = {t: w for t, w, _ in literal(u, 2*min(i, j)+5)}
            for t, (_, w) in enumerate(SOURCE.states(u, max(boundaries))):
                if t in boundaries:
                    self.assertEqual(w, boundaries.pop(t))
            self.assertFalse(boundaries)
