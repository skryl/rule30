import unittest

from research.transit.instruction.transit_instruction import (ROOT, WIDTH, apply, coverage, encode, five, instruction,
                                 orbit, replay, selectors, shear, wall)


class InstructionTest(unittest.TestCase):
    def test_decode(self):
        for x in range(1 << 12):
            q = instruction(x)
            self.assertEqual(apply(q, x & 3), five(x) & 3)
            self.assertEqual(shear(q), 1-shear(instruction(x ^ 4)))
            self.assertEqual(q, instruction(x ^ 3))

    def test_wall(self):
        phases = wall()
        lights = 0
        for x in phases:
            lights |= x
        free = [i+1 for i in range(WIDTH) if not lights >> i & 1]
        self.assertEqual(free, [3, 8, 29, 400])
        for bit, shift in zip(free, (1, 2, 4, 8)):
            for t, x in enumerate(phases):
                self.assertEqual((x ^ phases[(t+shift) % 16]) & ((2 << bit)-1), 1 << bit)
        self.assertEqual(coverage(), 6097)

    def test_scripts(self):
        n = 10
        self.assertEqual(orbit(n)[0], (-1, -3, -4, -6, -7, -9, -15, -16, -24, -25))
        for delays in (range(n), [0]*n, [3*u % n for u in range(n)]):
            phases = set()
            for script in range(1 << n):
                m = encode([script >> u & 1 for u in range(n)], delays)
                phases.add(m)
                for start in (m, m+(1 << n)):
                    self.assertEqual(selectors(n, start, delays), script)
            self.assertEqual(phases, set(range(1 << n)))

    @unittest.skipUnless((ROOT / "orbit_fast").is_file(), "build orbit_fast for this replay")
    def test_replay(self):
        self.assertIn(replay(), ("scalar", "avx2", "avx512"))
