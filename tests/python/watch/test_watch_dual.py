import unittest

from research.watch.dual import watch_dual as dual


def execute(commands, w):
    x = w << 1
    for c in dual.plan(commands):
        if (x & 1) and not c:
            raise AssertionError("unexpected alarm")
        x = dual.tick(c, x)
    if x & 1 or not dual.locked(x >> 1):
        raise AssertionError("lost register")
    return x >> 1


class Dual(unittest.TestCase):
    def test_decoders(self):
        for i in range(4):
            a, b = i & 1, i >> 1
            q, r = a ^ b, 1 - a
            w = execute(dual.setup(a, b), (1 << 1536) | i)
            self.assertEqual((w & 1, w >> 8 & 1), (q, r))
            for g in range(16):
                for c in (None, 0, 1):
                    z = execute(dual.action(g, c), w)
                    j = q + 2 * (r if c is None else c)
                    self.assertEqual(z & 1, g >> j & 1)
                    if c is None:
                        self.assertEqual(z >> 8 & 1, r)
                        self.assertEqual(z.bit_length() - w.bit_length(), 400)
                    else:
                        self.assertEqual(z.bit_length() - w.bit_length(), 600 if g in (3, 6) else 500)

    def test_cones(self):
        self.assertIsNotNone(dual.replay(6, 0, 1).stable)
        self.assertEqual(dual.replay(6, 1, 1, 1).first, 6201)

    def test_intervention(self):
        self.assertEqual(dual.diagnostic(1, 0), (6001, None, None))
        for i in range(4):
            a, b = i & 1, i >> 1
            w = execute(dual.setup(a, b), 0)
            for delta in (0, 1, 256):
                v = w ^ delta
                z = execute(dual.DRIVE, v)
                self.assertEqual(z & 1, (v & 1) & (1 - (v >> 8 & 1)))


if __name__ == "__main__":
    unittest.main()
