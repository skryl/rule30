import unittest
from itertools import product

from research.march.spool.march_spool import install, location, patched, replay
from research.moving_reel.march_fifo.moving_reel_march_fifo import PAIR


class SpoolTests(unittest.TestCase):
    def test_composed(self):
        program = "6ed8"
        for x, y in product(range(2), repeat=2):
            z = install(program, x, y)
            _, seen, _, at = replay(z, len(program))
            a, b = x, y
            for j, letter in enumerate(program):
                i = 2+5*j
                self.assertEqual(seen[i], PAIR[2*a+b])
                self.assertEqual(seen[i+1] & 8191, a << 12)
                self.assertEqual((seen[i+2] >> 12) & 1, b)
                a, b = b, (int(letter, 16) >> (2*a+b)) & 1
            self.assertEqual(seen[-4], PAIR[2*a+b])
            self.assertEqual(seen[-3] & 8191, a << 12)
            self.assertEqual(seen[-2] & 8191, 0x17d2 if a else 0x12d2)
            self.assertEqual(seen[-1] & 8191, 0x17b2 if a else 0x1c9a)
            self.assertEqual(at, 50097 if a else None)

    def test_front(self):
        for x, y in product(range(2), repeat=2):
            _, _, _, at = replay(install("", x, y), 0)
            self.assertEqual(at, 10057 if x else None)

    def test_patched_startup(self):
        for v, second in product(range(2), repeat=2):
            n = 3
            row = install(("8" if v else "e")*n, v, v)
            tick, site = location(n, 1, second)
            alt = patched(row, tick, site)
            self.assertEqual((row.left, row.right, row.data[-24:]),
                             (alt.left, alt.right, alt.data[-24:]))
            _, old, before, at = replay(row, n)
            _, new, after, other = replay(alt, n)
            _, diagnostic, edited, _ = replay(row, n, flip=(tick, site))
            i = tick//26
            self.assertEqual(old[:i], new[:i])
            self.assertEqual(old[i] ^ new[i], 1 << 12)
            self.assertEqual(new[i+1:], diagnostic[i+1:])
            self.assertEqual(before[:tick+1], after[:tick+1])
            self.assertEqual(after, edited)
            self.assertEqual((at, other), (40087, None) if v else (None, 40087))

    def test_invert(self):
        z = install("88", 1, 1, True)
        self.assertIsNone(replay(z, 2)[3])
        self.assertEqual(replay(patched(z, *location(2, 0, True)), 2)[3], 30077)
