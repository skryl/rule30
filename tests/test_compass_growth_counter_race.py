import unittest

from research.compass_growth.counter_race.compass_growth_counter_race import MACHINE, bit, encode, invert, lower, replay, upper
from research.general.orbits.orbits import EXE, sample
from research.two_ray.overview.two_ray import State, validate


class TestRace(unittest.TestCase):
    def test_inverse(self):
        for u in range(256):
            for p in range(4):
                z = (invert(u, p) << 2) | p
                self.assertEqual(((z >> 2) ^ ((z >> 1) | z)) & 255, u)

    def test_independent_support(self):
        for x in range(4):
            for y in range(4):
                z = encode(x, y)
                self.assertEqual(z.data[: -z.start], lower(x))
                self.assertEqual(z.data[-z.start:], upper(y))
                self.assertEqual(z.data[-3:], "111")
                self.assertEqual(z[16+143*y], 0)
            t = 286*x+55
            self.assertNotEqual(z[11-t], bit(23-t))
            self.assertTrue(all(z[j] == bit(12+j) for j in range(12-t, 0)))
            self.assertTrue(all(z[j] == bit(12+j) for j in range(z.start-300, z.start)))

    def test_all_small_inputs(self):
        validate(MACHINE, State(0, 0, 0))
        self.assertEqual(len(MACHINE), 20)
        for x in range(4):
            for y in range(5):
                r = replay(x, y, legs=0, backend="python")
                if x < y:
                    self.assertIsNone(r.first)
                    self.assertEqual(r.events[-1].result, State(16, 0, y-x))
                    self.assertEqual(r.through, 286*x+64)
                else:
                    self.assertEqual(r.first, 286*y+26)
                    self.assertEqual(r.events[-1].result, State(3, x-y, 0))
                for e in r.events:
                    self.assertEqual(e.state.step(MACHINE), e.result)
                    if e.state.pc == 0:
                        self.assertEqual(e.pins, "100" if e.state.y == 0 else "101")
                    if e.state.pc == 1:
                        self.assertEqual(e.pins, "000" if e.state.x == 0 else "001")

    def test_surplus(self):
        for x, y, n in ((1, 3, 1), (2, 3, 3)):
            r = replay(x, y, n, "python")
            self.assertIsNone(r.first)
            self.assertEqual(r.events[-1].result, State(4, (y-x)*3**((n+1)//2), 0))
            self.assertTrue(all(e.state.step(MACHINE) == e.result for e in r.events))

    def test_one_site_interventions(self):
        for x, y in ((2, 2), (1, 3)):
            z = encode(x, y)
            for i in range(min(x, y)+1):
                t = 286*i+25
                seen = sample(z, [(t+1, -2, 4)], "python", flip=(t, 2))[1]
                self.assertEqual(seen[0] == "0011", i < y)
                if i < y:
                    t = 286*i+52
                    seen = sample(z, [(t+k, -2, 4) for k in range(8)], "python", flip=(t, 4))[1]
                    self.assertEqual(seen.index("0011"), 7)

    def test_physical_remainder(self):
        for x in range(3):
            for y in range(x+1, x+5):
                z = encode(x, y)
                pos = 143*(y-x)-13
                seen = sample(z, [(286*x+55, 12, pos-11)], "python")[1][0]
                self.assertEqual(seen[:-1], "".join(str(bit(12+i)) for i in range(12, pos)))
                self.assertNotEqual(int(seen[-1]), bit(12+pos))

    @unittest.skipUnless(EXE.is_file(), "needs make orbit_fast")
    def test_native(self):
        x, y = 2, 4
        a, b = replay(x, y, 1, "scalar"), replay(x, y, 1, "python")
        self.assertEqual((a.events, a.first, a.through), (b.events, b.first, b.through))

    def test_inputs(self):
        for x, y, n in ((-1, 0, 0), (0, -1, 0), (0, 0, -1)):
            with self.assertRaises(ValueError):
                replay(x, y, n)
