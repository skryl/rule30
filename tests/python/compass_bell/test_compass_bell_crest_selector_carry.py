import random
import unittest

from research.compass_bell.crest_selector_carry import compass_bell_crest_selector_carry as s
from research.general.orbits.orbits import EXE


def forward(x, steps):
    for _ in range(steps):
        x ^= (x >> 1) | (x >> 2)
    return x


class CarryTest(unittest.TestCase):
    def test_mixed_difference(self):
        rng = random.Random(357)
        for m in (1, 2, 4, 8):
            for t in range(2*m+1):
                x = rng.getrandbits(4*m+2*t+2)
                values = [0, 0]
                for a in range(1 << m):
                    mask = sum(((a >> i) & 1) << (2*i+1) for i in range(m))
                    y = forward(x ^ mask, t)
                    values[0] ^= y & 1
                    values[1] ^= forward(y, m) & 1
                self.assertEqual(values[0] ^ values[1], 1-((forward(x, t) >> (2*m)) & 1))
                if t < m:
                    self.assertEqual(values[0], 0)

    def test_consistency(self):
        p = s.build("1", 0, "10"*90)[1]
        q = s.build("1", 0, "10"*90+"11"*256)[1]
        self.assertEqual(p, q[:len(p)])

    @unittest.skipUnless(EXE.is_file(), "needs exact orbit tools")
    def test_single_change(self):
        g = s.replay("1", 0, "01"*2048)
        self.assertEqual(g.indices, (0, 1024, 2048, 4096))
        self.assertEqual((g.launched, g.idle), ("1100", "0011"))
        h = s.replay("00", 1, "0110"*530)
        self.assertEqual(h.indices, (0, 1024, 2048))
        self.assertTrue(all(a != b for a, b in zip(h.launched, h.idle)))
