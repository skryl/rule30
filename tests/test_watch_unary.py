import itertools
import unittest

from research.watch.unary import watch_unary as u
from research.general.watched.watched import locked


class CounterTest(unittest.TestCase):
    def test_rise_bound(self):
        # Enumerate just the surviving prefixes, allowing every next seven bits.
        words = list(range(0, 16, 2))
        for n, expected in enumerate((20, 16, 12, 0), start=1):
            words = [x for z in words for k in range(128)
                     if (x := z + (k << (7*n - 3))) % 128 != 50
                     and u.four(x) % (1 << (7*n)) == u.pack(n, 0)]
            self.assertEqual(len(words), expected)

    def test_raw_suffix(self):
        for x in range(256):
            for d in (0, 1, 7):
                n, y = u.split(u.pack(d, x))
                self.assertEqual(u.pack(n, y), u.pack(d, x))
                u.history(n, y, 8)
        self.assertEqual(u.advance(0, 0x1FF252)[0], 3)

    def test_repeated_turns(self):
        for n, t in enumerate((4, 92, 264, 308)):
            when, d, x = u.history(n, u.SAMPLE)[-1]
            self.assertEqual((when, d, x & 1), (t, 0, 1))
        for n in (4, 10, 101):
            visits = u.history(n, u.SAMPLE)
            depths = [d-n for _, d, _ in visits]
            self.assertEqual([k for k, _ in itertools.groupby(depths)],
                             [0, -1, 0, -1, -2, -1, -2, -1, -2, -3, -4])
            self.assertTrue(locked(visits[-1][2] >> 1))

    def test_all_policies(self):
        for g, h, a, b in itertools.product(range(16), range(16), range(2), range(2)):
            self.assertEqual((u.LAYOUT[g][h] >> 15) & 3, 0)
            x = u.load(g, h, a, b)
            self.assertEqual((x >> 15) & 3, a + 2*b)
            for d in (0, 1):
                u.steady(g, h, a, b, d, 1)

    def test_upper_and_extra_blocks(self):
        for g, h, a, b in itertools.product((0, 6, 8, 15), (6, 9), range(2), range(2)):
            u.steady(g, h, a, b, 70, 10, extra=(1 << 211) - 1)

    def test_release_and_resume(self):
        for g, h, a, b in itertools.product(range(16), range(16), range(2), range(2)):
            result = u.replay(g, h, a, b, pairs=0, ops="1?")
            sub, flag = u.gate(g, a, b), u.gate(h, a, b)
            if flag:
                self.assertEqual(result.first, 142 if sub else 165)
            elif sub:
                self.assertEqual(result.first, 266)
            else:
                self.assertEqual(result.stable, 430)

    def test_active_site(self):
        for a, b, delay in itertools.product(range(2), range(2), (0, 4, 20)):
            pairs = delay + 6
            x = u.replay(6, 6, a, b, pairs, "-")
            y = u.replay(6, 6, a, b, pairs, "-", change=delay)
            self.assertEqual(x.first, 142 + 8*pairs if a ^ b else None)
            self.assertEqual(y.first, None if a ^ b else 165 + 8*pairs)

    def test_bad_inputs(self):
        with self.assertRaises(ValueError):
            u.advance(0, 50)
        with self.assertRaises(ValueError):
            u.replay(0, 15, 0, 0, 1, change=0)
        with self.assertRaises(ValueError):
            u.replay(0, 0, 0, 0, 1, change=1)


if __name__ == "__main__":
    unittest.main()
