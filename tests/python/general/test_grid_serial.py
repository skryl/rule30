"""Address returns, regenerated stripes and the serial arithmetic gate."""

from itertools import combinations, product
import unittest

from research.general.grid_delay import grid_receiver as r
from research.general.grid_delay import grid_running as g
from research.general.grid_delay import grid_serial as s


def set_bit(x, width, i, b):
    return (x & ~(1 << (width + i))) | (b << (width + i))


class RouteTest(unittest.TestCase):
    def test_destinations(self):
        width = 56
        sites = g.addresses(12)
        for t, x in g.epochs(width, 8192):
            if t == 0:
                continue
            i = g.active(x, width)
            n, j, y = s.move(x, width, 8192)
            self.assertEqual(n, t & -t)
            self.assertLess(j, i)
            q = sites[sites.index(i) + 1]
            earlier = r.evolve(g.five(width), t - n)
            self.assertEqual(j == q, not r.coordinate(earlier, width, q))
            self.assertEqual(r.coordinate(y ^ earlier, width, q), 1)
            for k in range(j + 1, i):
                z = x ^ (1 << (width + k))
                self.assertEqual(g.active(z, width), i)
                self.assertEqual(s.move(z, width, n)[:2], (n, k))

    def test_finite_paths(self):
        width = 60
        sites = g.addresses(11)
        for path in combinations(range(8), 4):
            old = sum(8 << j for j in path[:-1])
            end = path[-1]
            words = set()
            for m in range(8):
                t = (8 << end) * (2 * m + 1)
                x = r.evolve(g.five(width), t - old)
                self.assertEqual(g.active(x, width), sites[path[0]])
                for j in path[1:]:
                    _, i, x = s.move(x, width, t)
                    self.assertEqual(i, sites[j])
                words.add(g.physical(x, width, sites[end + 1:end + 4]))
            self.assertEqual(len(words), 8)

    def test_only_consecutive_levels_eventually(self):
        width = 50
        sites = g.addresses(13)
        for t in range(8, 1024, 8):
            x = r.evolve(g.five(width), t)
            for _ in range(10):
                n, j, y = s.move(x, width, 1 << 15)
                if n == t:
                    self.assertEqual(sites.index(j), sites.index(g.active(x, width)) + 1)
                    break
                t += n
                x = y
            else:
                self.fail("no consecutive-level tail reached")


class PreparationTest(unittest.TestCase):
    def test_eight_tick_prediction(self):
        width = 64
        self.assertEqual(r.evolve(s.prior(width), 8), g.five(width))
        for t, x in g.epochs(width, 8192):
            self.assertEqual(s.upcoming(x, width), g.active(r.evolve(x, 8), width))

    def test_local_stripe_collapse(self):
        width = 72
        for phase, n, d, fill in product(range(6), (1, 4, 9), range(2), range(2)):
            i = -64 + phase
            strip = range(i + 1, i + 17 + 4 * n)
            x = ((1 << (width + 20)) - 1) * fill
            for j in strip:
                x = set_bit(x, width, j, s.stripe(j))
            x = set_bit(x, width, i, d ^ s.stripe(i))
            y = r.evolve(x, 7)
            z = r.evolve(x, 8)
            self.assertEqual(r.coordinate(y, width, i), 1 - d)
            self.assertEqual(r.coordinate(z, width, i), d)
            self.assertTrue(all(g.physical(y, width, range(i + 1, i + 3 + 4 * n))))
            self.assertFalse(any(g.physical(z, width, range(i + 1, i + 1 + 4 * n))))
            p, q, b = g.physical(z, width, (i - 1, i - 2, i - 3))
            for _ in range(n):
                z = r.evolve(z, 2)
                b ^= d & int(p == q)
                self.assertEqual(g.physical(z, width, (i, i - 1, i - 2, i - 3)),
                                 (d, p, q, b))

    def test_generated_stripe_and_suffix(self):
        width = 72
        sites = (-43, -44, -46)
        stride = 8 << 16
        start = g.five(width)
        x = start
        seen = {dt: set() for dt in (0, 7, 8, 9, 10, 21)}
        for _ in range(8):
            x = r.evolve(x, stride - 8)
            i = sites[0]
            self.assertTrue(g.marked(x, width))
            self.assertEqual((x ^ s.prior(width)) >> (width + i + 1), 0)
            d = r.coordinate(x, width, i) ^ s.stripe(i)
            self.assertEqual(r.coordinate(r.evolve(x, 7), width, i), 1 - d)
            for dt, words in seen.items():
                words.add((d, *g.physical(r.evolve(x, dt), width, sites[1:])))
            x = r.evolve(x, 8)
            self.assertEqual((x ^ start) >> (width + i + 1), 0)
            self.assertEqual(r.coordinate(x, width, i), d)
        self.assertTrue(all(len(words) == 8 for words in seen.values()))


class SerialTest(unittest.TestCase):
    def test_four_bit_register(self):
        width = 56
        ticks = 512 * 256
        sites = g.addresses(14)
        self.assertEqual(sites[6:10], (-22, -23, -25, -29))
        rows = list(s.markers(width, ticks))
        self.assertEqual([t for t, _ in rows], list(range(0, ticks, 512)))
        all_words = set()
        for t, x in rows:
            m = t // 512
            d, p, z, b = s.decode(x, width)
            self.assertEqual(d + 2 * p + 4 * z + 8 * b, m % 16)
            self.assertEqual(r.coordinate(x, width, -24), p & (1 - d))
            all_words.add((d, p, z, b, *g.physical(x, width, sites[10:])))
            v = z ^ (d & (1 - p))
            self.assertEqual(tuple(s.trace(x, width)),
                             (v, b, b ^ d ^ (d & p & v), b ^ (d | (1 - p)) ^ v,
                              v ^ d, b ^ (d & p & z)))
        self.assertEqual(len(all_words), 256)

    def test_independent_midpoint_and_carry(self):
        width = 48
        for _, x in s.markers(width, 512 * 16):
            d, p, _, b = s.decode(x, width)
            for v in (0, 1):
                y = set_bit(r.evolve(x, 2), width, -25, v)
                self.assertEqual(r.coordinate(y ^ r.evolve(y, 1), width, -26),
                                 v | (p & (1 - d)))
                self.assertEqual(r.coordinate(r.evolve(y, 234), width, -29),
                                 b ^ d ^ (d & p & v))
                self.assertEqual(r.coordinate(r.evolve(y, 346), width, -29),
                                 b ^ (d | (1 - p)) ^ v)
                self.assertEqual(r.coordinate(r.evolve(y, 510), width, -25), v ^ d)
                y = set_bit(r.evolve(x, 236), width, -29, v)
                self.assertEqual(r.coordinate(r.evolve(y, 311), width, -29), v ^ d)


if __name__ == "__main__":
    unittest.main()
