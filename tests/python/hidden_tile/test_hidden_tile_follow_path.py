"""Two computed indices. Compare actual marker dates, controls and exteriors."""

from itertools import product
import unittest

from research.general.orbits.orbits import EXE
from research.hidden_tile.follow.hidden_tile_follow_path import (
    Block, install, plate, replay,
)
from research.hidden_tile.follow.hidden_tile_follow_phase import SPAN, consume


class Path(unittest.TestCase):
    def test_balanced(self):
        for u, v, p in product(("00", "01", "10", "11"), repeat=3):
            b = Block(u, v, p+"1")
            s, t, w = "low", 0, 0
            for cmd in b.commands():
                s, dt = consume(s, cmd)
                w += SPAN[cmd]
                t += dt
            self.assertEqual((s, w, t), ("low", 2*759960+13860, 2*573300+10460))

    def test_inputs(self):
        with self.assertRaises(ValueError):
            Block("0", "1", "0")
        with self.assertRaises(ValueError):
            install("00", "01", [Block("", "", "1")])
        with self.assertRaises(ValueError):
            install("00", "01", [Block("", "", "1"), Block("0", "1", "10")])

    def test_independent_masks(self):
        def bits(data):
            return int(install(data[0], data[1], [Block(data[2], data[3], data[4:])]).data, 2)

        baseline = bits("000000")
        diff = 0
        for k in range(6):
            mask = baseline ^ bits("0"*k+"1"+"0"*(5-k))
            self.assertTrue(mask)
            self.assertFalse(diff & mask)
            diff |= mask
        self.assertEqual(diff, baseline ^ bits("111111"))

    def test_finite_exterior(self):
        ref = "".join(plate(1, (22+13*k) % 34)[::-1] for k in range(34))
        for n, m in [(0, 0), (1, 1), (2, 0), (3, 2)]:
            b = Block("0"*m, "1"*m, "0"*(m+1))
            x = install("0"*n, "1"*n, [b]*n)
            self.assertEqual((len(x.left), len(x.right)), (40596, 390))
            i = -x.start % 40596
            self.assertEqual(x.left, ref[i:]+ref[:i])
            self.assertEqual((x.start+len(x.data)-764) % 390, 0)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_requests(self):
        b = [Block("", "", "1"), Block("", "", "0")]
        for f, g, t, d in [("11", "11", 3653, "1"), ("01", "11", 17513, "0"),
                           ("10", "01", None, None)]:
            r = replay(f, g, b, diagnostic=True)
            self.assertEqual((r.tick, r.bit, r.flipped), (t, d, d))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_second_index(self):
        for a, t, d, u in [("0", 415391, "0", "1"), ("1", 423515, "1", "0")]:
            x = replay("1", "1", [Block(a, "1", "01")], diagnostic=True)
            self.assertEqual((x.tick, x.bit, x.later, x.flipped), (t, d, u, d))


if __name__ == "__main__":
    unittest.main()
