from itertools import product
from unittest import TestCase, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly.hidden_tile_holly import packet
from research.moving_reel.overview.moving_reel import rule
from research.moving_reel.sweep.moving_reel_sweep import block, neighboring, pairs, rail, replay
from research.general.orbits.orbits import EXE
from research.general.recurrent.recurrent import _evolve


class MovingReelSweep(TestCase):
    def test_common_boundary(self):
        for a, b, c, edit in product((0, 1), repeat=4):
            x = int(rail(a, b, c)[::-1], 2)
            for t, q in enumerate(pairs()):
                if t == 11:
                    self.assertEqual(x >> 102 & 1, rule(a, b, c))
                    x ^= edit << 102
                self.assertEqual(x & 3, q)
                x = _evolve(x, 1)
            p = packet(5 + 2*(rule(a, b, c) ^ edit))
            self.assertEqual(x % (1 << len(p)), int(p[::-1], 2))

    def test_rolling_register(self):
        for a, b, c, u, v, w in product((0, 1), repeat=6):
            z = 4*u+2*v+w
            maps = block(a, b, c)
            for f in maps[:-1]:
                z = f[z]
                self.assertEqual(z >> 1, 2*u+v)
            r = rule(a, b, c)
            self.assertEqual(z & 1, r)
            self.assertEqual(maps[-1][z], 4*v+2*r+rule(u, v, r))

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_native(self):
        src = neighboring("101101")
        self.assertEqual(replay(src)[1:], ("1111", "00"))
        self.assertEqual(replay(src, diagnostic=True)[1:], ("0111", "10"))
