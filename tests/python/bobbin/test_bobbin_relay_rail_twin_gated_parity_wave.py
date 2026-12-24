"""The westward result propagates at one site per tick without a moving reader."""

from itertools import product
import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_wave as wave


class WaveTests(unittest.TestCase):
    def test_cycle(self):
        for p in range(4):
            self.assertEqual(wave.band(p, 0), 0)
            self.assertEqual(wave.band(p, 1), p//2)
            for i in range(28):
                a, b, c = (wave.band(p, i+j) for j in range(3))
                self.assertEqual(c ^ (b | a), wave.band(p+1, i))

    def test_reverse(self):
        for p in range(4):
            out = set()
            for a, b in product(range(2), repeat=2):
                for i in range(20):
                    a, b = b, wave.band(p, i) ^ (a | b)
                out.add((a, b))
            self.assertEqual(len(out), 1)

    def test_program(self):
        for program in product(product(range(2), repeat=2), repeat=3):
            x = wave.panel(7, program, 128)
            for a, b in program:
                self.assertEqual((x & 1, x >> 1 & 1), (a, b))
                x = (x >> 2) ^ ((x >> 1) | x)
            self.assertEqual(x & ((1 << 28)-1), wave.MASK[2])

    @unittest.skipUnless((wave.REPO_ROOT / "preload_fast").is_file(), "make preload_fast")
    def test_changed(self):
        a, b, c = (wave.verify(1228, i, 0, wave.PROGRAMS[0]) for i in range(3))
        self.assertEqual(a[1:3], b[1:3])
        self.assertEqual(a.trace, "10")
        self.assertEqual(b.trace, "01")
        self.assertEqual(a.recurring, c.recurring)
        self.assertTrue(all(x != y for x, y in zip(a.recurring, b.recurring)))


if __name__ == "__main__":
    unittest.main()
