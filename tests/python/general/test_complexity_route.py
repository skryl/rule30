from itertools import product
from random import Random
from unittest import TestCase, skipUnless

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_finger as finger
from research.general.complexity import route
from research.general.orbits.orbits import EXE


def apply(commands, i):
    for b in commands:
        i = finger.UPDATE[int(b)][i]
    return i


class RouteTest(TestCase):
    def test_four_calls(self):
        for word, perm, calls in route.CODES:
            self.assertEqual((len(word), word.count("X")), (10, 4))
            self.assertEqual(sorted(perm), list("01234"))
            for i in range(5):
                self.assertEqual(apply(word.replace("X", "0"), i), i)
                self.assertEqual(apply(word.replace("X", "1"), i), int(perm[i]))
                for x, y in product(range(2), repeat=2):
                    j = i
                    for m, b in zip(calls, (x, y)*2, strict=True):
                        if b:
                            j = int(route.CODES[m][1][j])
                    self.assertEqual(j, int(perm[i]) if x and y else i)

    def check(self, f, d, x, z):
        edges = {(i, y) for i, y in enumerate(f) if y is not None}
        k = x
        for _ in range(1 << d):
            if k is None or k == z:
                break
            k = f[k]
        self.assertEqual(apply(route.commands(len(f), d, x, z, edges), 2) == 2, k == z)

    def test_all_two_vertex_graphs(self):
        for f in product((0, 1, None), repeat=2):
            for x, z, d in product(range(2), repeat=3):
                self.check(f, d, x, z)

    def test_deeper(self):
        rng = Random(30)
        for n, d in [(1, 0), (3, 2), (5, 2), (4, 3)]:
            for _ in range(4):
                f = [rng.choice([None, *range(n)]) for _ in range(n)]
                self.check(f, d, rng.randrange(n), rng.randrange(n))
        self.check([1, 2, 3, 0], 2, 0, 3)
        self.check([1, 2, 3, 0], 1, 0, 3)
        self.check([1, 0, None, 3], 2, 0, 3)

    def test_changing_layers(self):
        rng = Random(62)
        for n, d in [(3, 2), (4, 1)]:
            tables = [[rng.randrange(n) for _ in range(n)] for _ in range(1 << d)]
            for x in range(n):
                k = x
                for layer in tables:
                    k = layer[k]
                for z in range(n):
                    def word():
                        for i in range(route.size(n, d)):
                            key = route.matrix.command(n, d, x, z, i, route.CODES)
                            if isinstance(key, int):
                                yield key
                            else:
                                t, a, b = key
                                yield int(tables[t][a] == b)

                    self.assertEqual(apply(word(), 2) == 2, k == z)

    def test_projection(self):
        n, d = 5, 2
        keys = [route.command(n, d, 1, 3, j) for j in range(route.size(n, d))]
        self.assertEqual({a for a, b in (k for k in keys if isinstance(k, tuple))}, {0, 1, 2, 4})
        with self.assertRaises(ValueError):
            route.predict(2, 1, 0, 1, [(0, 0), (0, 1)])
        with self.assertRaises(ValueError):
            route.predict(2, 1, 0, 1, [(0, 2)])

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_orbit(self):
        for y in (0, 1):
            _, tick, site, bit = route.predict(2, 1, 0, 1, [(0, y)])
            self.assertEqual((tick, site, bit), (549192, -227309, y))
