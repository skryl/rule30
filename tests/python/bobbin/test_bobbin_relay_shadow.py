"""AND-controlled growing clock and subsequent literal gate chain."""

import unittest
from itertools import product

from research.bobbin.relay.bobbin_relay_shadow import (
    RECORDS, chain, check_masks, direct, move, previous, word,
)
from research.general.orbits.orbits import EXE


class Shadow(unittest.TestCase):
    def test_shield(self):
        for t in range(120):
            for suffix in (0, 0xe71ba):
                cases = [move((suffix << 4) | u, t) >> 3 for u in (4, 5, 6)]
                self.assertEqual(len(set(cases)), 1)
            self.assertEqual(move(4, t), move(1, t) << 2)
            self.assertEqual(move(7, t), move(1, t+1))

    def test_clock(self):
        width = 4096
        low, high = 4, 7
        sizes = {4: 3, 10: 6, 18: 12, 66: 24}
        for n in range(1, 67):
            low = previous(low, width)[0]
            high = previous(high, width)[0]
            if n in sizes:
                for data, p in ((low, 2*sizes[n]), (high, sizes[n])):
                    tail = data >> (width-2*p)
                    self.assertEqual(tail >> p, tail & ((1 << p)-1))
                    for j in range(1, p):
                        self.assertNotEqual((tail ^ (tail >> j)) & ((1 << p)-1), 0)

    def test_masks(self):
        check_masks()
        for op, (_, position, _) in RECORDS.items():
            self.assertEqual(word(op, 1)^word(op, 0), 1 << position)

    def test_override(self):
        for a, b in product(range(2), repeat=2):
            for changes in range(128):
                commands = list(zip(RECORDS, (1, 1, 0, 1, 1, 0)))
                out = chain(a, b, commands, changes)
                self.assertEqual(int(out[0]), (a & b) ^ (changes & 1))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_direct(self):
        for a, b, v in product(range(2), repeat=3):
            self.assertEqual(direct(a, b, v)[1][:2], [str(a & b), str(v)*2])


if __name__ == "__main__":
    unittest.main()
