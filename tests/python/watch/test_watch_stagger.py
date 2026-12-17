import unittest
from itertools import product

from research.watch.program.watch_program import plan
from research.watch.stagger.watch_stagger import OTHER, WORDS, commands, load, pair, replay


class TestStagger(unittest.TestCase):
    def test_inputs(self):
        for a, b, c in product((0, 1), repeat=3):
            x = load(a, b, c, extra=0xBC)
            self.assertEqual(x ^ load(0, 0, 0, extra=0xBC), a | b << 2 | c << 15)
            self.assertEqual(x >> 187, 0xBC)
        self.assertEqual(len(plan(commands(123, "1?-0"))), 30*123 + 388 + 400)

    def test_countdown(self):
        for a, b, c in product((0, 1), repeat=3):
            result = replay(a, b, c, 24, 24, autonomous=True)
            self.assertEqual(result.first, 960 + 3*(1-a))
            self.assertEqual(len(result.visits), 25)
            self.assertEqual(result.accumulator, ())
            for j, (t, n, x) in enumerate(result.visits):
                self.assertEqual((t, n), (240 + 30*j, 24 - j))
                u, v = pair(b, c, j)
                self.assertEqual(x % (1 << 43), WORDS[a][u + 2*v])

    def test_selected(self):
        for a, b, c in product((0, 1), repeat=3):
            for d in range(4):
                out = replay(a, b, c, d, d, extra=0xAAF)
                value = (3 - b - 2*c + d) % 4
                q = value >> a & 1
                self.assertEqual(out.accumulator, ((30*d + 328, q),))
                self.assertEqual((out.first, out.stable),
                                 (30*d + 329, None) if q else (None, 30*d + 388))

    def test_flip(self):
        for b, c in product((0, 1), repeat=2):
            for d in (6, 9, 11):
                original = replay(1, b, c, d, d)
                u, v = pair(b, c, d)
                self.assertEqual(original.accumulator, ((30*d + 328, v),))
                for j in (0, d-6):
                    out = replay(1, b, c, d, d, change=j)
                    self.assertEqual(out.accumulator, ((30*d + 328, u),))
                    self.assertEqual(out.visits[:j], original.visits[:j])
                    self.assertEqual(original.visits[j][2] ^ out.visits[j][2], 1)
                    self.assertEqual(out.visits[-1][2] % (1 << 39), OTHER[u])
                    self.assertEqual(out.first == original.first, u == v)

    def test_continue(self):
        result = replay(1, 1, 0, 100, 100, "1?0-1?")
        self.assertEqual(result.first, 3829)
        self.assertEqual([q for t, q in result.accumulator], [1, 0, 0, 1, 0, 1])
        flipped = replay(1, 1, 0, 100, 100, "1?0-1?", change=50)
        self.assertEqual(flipped.first, 3429)

    def test_mismatch(self):
        for a in (0, 1):
            for d, r in ((0, 1), (1, 0), (29, 7), (14, 35)):
                out = replay(a, 1, 1, d, r, "101?")
                expected = 30*d+240+3*(1-a) if d < r else 30*r+241
                self.assertEqual((out.first, out.stable, out.accumulator), (expected, None, ()))

    def test_invalid(self):
        for a, d, r, j in ((0, 6, 6, 0), (1, 6, 5, 0), (1, 5, 5, 0), (1, 10, 10, -1)):
            with self.assertRaises(ValueError):
                replay(a, 1, 0, d, r, change=j)
        with self.assertRaises(ValueError):
            replay(1, 2, 0, 0, 0)
