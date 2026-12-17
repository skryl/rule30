from itertools import product
from unittest import TestCase, skipUnless

from research.moving_reel.overview.moving_reel import board, replay
from research.general.orbits.orbits import EXE


class MovingReel(TestCase):
    def test_inputs(self):
        x = board(0, 0, 0, 0, 0, 0)
        for a, b, c in product((0, 1), repeat=3):
            y = board(a, b, c, 0, 0, 0)
            self.assertEqual([i for i in range(-132, 52) if x[i] != y[i]],
                             [i for i, z in ((0, c), (3, b), (6, a)) if z])

    def test_all(self):
        for args in product((0, 1), repeat=6):
            _, f, ordinary, out = replay(*args, backend="python")
            _, _, edited, after = replay(*args, backend="python", diagnostic=True)
            self.assertEqual(ordinary, f)
            self.assertNotEqual(edited, f)
            self.assertEqual(out != after, args[3:5] == (1, 1))

    @skipUnless(EXE.is_file(), "make orbit_fast")
    def test_native(self):
        for args in product((0, 1), repeat=6):
            for edit in (False, True):
                mode, *_ = replay(*args, diagnostic=edit, left="10011001", right="110110")
                self.assertNotEqual(mode, "python")
