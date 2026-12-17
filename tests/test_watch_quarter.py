import unittest

from research.watch.program.watch_program import plan
from research.watch.quarter.watch_quarter import ADDRESSES, MASK, WORDS, commands, load, replay, value


class TestQuarter(unittest.TestCase):
    def test_inputs(self):
        for a in (0, 1):
            for b in (0, 1):
                x = load(a, b, 17)
                self.assertEqual(x ^ load(0, 0, 17), (a << 1) | (b << 18))
                self.assertEqual(x >> 117, 17)
        for g in range(16):
            self.assertEqual(len(plan(commands(g, 17, "1-?"))), 30*17 + 244 + 300)

    def test_routes(self):
        for g in range(16):
            for a in (0, 1):
                for b in (0, 1):
                    d = 4
                    r = replay(g, a, b, d, d, extra=0xF129)
                    for j, (t, n, x) in enumerate(r.visits[4:]):
                        self.assertEqual((t, n), (120+30*j, d-j))
                        p = (1-a+2*int(a == b)+j) % 4
                        self.assertEqual(x & MASK, WORDS[p])
                    q = g >> p & 1
                    self.assertEqual(r.accumulator, ((304, q),))
                    self.assertEqual((r.first, r.stable), (305, None) if q else (None, 364))

    def test_additions(self):
        result = replay(6, 0, 0, 102, 102, "1?0-1?")
        self.assertEqual(result.first, 3745)
        self.assertEqual([q for t, q in result.accumulator], [1, 0, 0, 1, 0, 1])
        digits = [(x >> 3 & 1, x >> 28 & 1) for t, n, x in result.visits[4:]]
        for (u, v), (a, b) in zip(digits, digits[1:]):
            self.assertEqual((a, b), (1-u, v ^ u))

    def test_counts(self):
        for d, r, t in ((0, 1, 120), (1, 0, 121), (29, 7, 331), (14, 35, 540)):
            out = replay(7, 1, 0, d, r, "101?")
            self.assertEqual((out.first, out.stable, out.accumulator), (t, None, ()))

    def test_change(self):
        for a in (0, 1):
            for b in (0, 1):
                original = replay(12, a, b, 10, 10)
                for j in range(6):
                    out = replay(12, a, b, 10, 10, change=j)
                    i = j + 4
                    self.assertEqual(original.visits[:i], out.visits[:i])
                    self.assertEqual(original.visits[i][2] ^ out.visits[i][2],
                                     1 << ADDRESSES[value(a, b, j)])
                    self.assertEqual({original.first, out.first}, {None, 485})
                    self.assertEqual({original.stable, out.stable}, {None, 544})

    def test_invalid(self):
        for d, r, j in ((4, 4, 0), (6, 5, 0), (5, 5, 1), (5, 5, -1)):
            with self.assertRaises(ValueError):
                replay(12, 0, 1, d, r, change=j)
        with self.assertRaises(ValueError):
            replay(16, 1, 0, 0, 0)
        with self.assertRaises(ValueError):
            replay(3, 0, 2, 0, 0)
