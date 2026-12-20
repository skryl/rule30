import unittest
from itertools import product

from research.general.grid_revisit import grid_revisit_visit_quad_spread as spread
from research.general.grid_revisit.grid_revisit_visit_quad import act
from research.general.orbits.orbits import EXE


class SpreadTest(unittest.TestCase):
    def test_independent_inputs(self):
        for u, b, c in product([0, 1, 9], range(2), range(2)):
            x, y = (spread.install(u, h, b, c).data for h in range(2))
            self.assertEqual(len(x), spread.boundary(u)+42)
            self.assertEqual(int(x, 2) ^ int(y, 2), 1 << 9)
        with self.assertRaises(ValueError):
            spread.install(-1, 0, 1, 0)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the spread replay")
    def test_unedited_and_flipped(self):
        for h, b, c, flip in product(range(2), repeat=4):
            with self.subTest(h=h, b=b, c=c, flip=flip):
                u = 3*h+2*b+c
                engine, obs = spread.replay(u, h, b, c, flip=flip)
                self.assertNotEqual(engine, "python")
                z = b ^ c ^ flip
                v = (b, z ^ b, 1, (1-b) & (c ^ z))
                words = [f"{b}{c}10"]
                for j in range(3):
                    v = act(2+j, *v)
                    words.append("".join(map(str, v)))
                self.assertEqual(obs, spread.Report(b ^ c, tuple(words), 3*(u+1), h))
                self.assertEqual(int(obs.registers[2][1]), z)
                self.assertEqual(obs.registers[3][2:], f"{z}{z ^ ((1-b) & c)}")


if __name__ == "__main__":
    unittest.main()
