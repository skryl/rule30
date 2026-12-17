import unittest
from itertools import product

from research.forward_loom.atlas.forward_loom_atlas import commands, initial, replay, timing


class AtlasTests(unittest.TestCase):
    def test_geometry(self):
        t, s = 1+(1 << 54), list(timing(3))
        self.assertEqual(s, [(11, -12), (26, -36), (15*t+11, -24*t-12)])
        for bits in ("000", "1010", "0101"):
            x = initial(bits, (1,)*(len(bits)-3))
            self.assertEqual(x.start, s[len(bits)-3][1])
            self.assertEqual(x.start+len(x.data), 18)

    def test_all_inputs(self):
        for bits in product("01", repeat=4):
            w = "".join(bits)
            a = replay(w, backend="python")
            b = replay(w, backend="python", flip=0)
            self.assertEqual(a.sites, (14, -10))
            self.assertEqual(a.emitted, a.simultaneous)
            self.assertNotEqual(b.simultaneous[0], a.emitted[0])
            self.assertEqual(b.simultaneous[1], a.emitted[1])
            self.assertEqual(replay(w).simultaneous, a.simultaneous)

    def test_serial_waits(self):
        for bits in product("01", repeat=4):
            w = "".join(bits)+"101011"
            replay(w, gaps=(1, 4, 6, 8, 12, 18, 20), backend="python")
        moves = commands("01011", (1, 6))
        self.assertEqual(moves, [("scan", "1"), ("scan", "0"), ("count", "0"),
                                 ("count", "0"), ("half", "0"), ("half", "0"),
                                 ("half", "1"), ("scan", "0")])

    def test_errors(self):
        for bits in ("", "0", "00", "00000", "002"):
            with self.assertRaises(ValueError):
                replay(bits)
        with self.assertRaises(ValueError):
            commands("0101", (2,))
        with self.assertRaises(ValueError):
            replay("0101", flip=1)


if __name__ == "__main__":
    unittest.main()
