from itertools import permutations, product
from os import getenv
from random import Random
from unittest import TestCase, skipUnless

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_finger as finger
from research.general.complexity import graph_alarm, matrix, permute
from research.general.orbits.orbits import EXE


ID = tuple(range(5))


def mul(a, b):
    return tuple(b[k] for k in a)


def actions(word):
    result = ID
    for b in word:
        result = mul(result, finger.UPDATE[b])
    return result


def value(tables, key):
    if isinstance(key, int):
        return key
    t, x, z = key
    return int(tables[t][x] == z)


def act(mode, hue):
    return tuple(map(int, permute.CODES[mode][hue][1]))


class PermutationTest(TestCase):
    def test_paired_inputs(self):
        for m, h in product(range(4), repeat=2):
            word, _, inverse, prepare = permute.CODES[m][h]
            self.assertEqual(len(word), 15)
            for p, q in product(range(2), repeat=2):
                bits = word.replace("p", str(p)).replace("q", str(q))
                expected = mul(act(m, h) if p else ID, act(m, inverse) if q else ID)
                self.assertEqual(actions(map(int, bits)), expected)
            a, b = act((m+1) % 4, permute.SPIN[m]), act(m, prepare)
            undo = tuple(a.index(s) for s in ID)
            self.assertEqual(mul(mul(a, b), undo), mul(act(m, h), b))
            for k in range(4):
                self.assertEqual(mul(act(m, h), act(m, k)), mul(act(m, k), act(m, h)))

    def test_all_small_products(self):
        for n, d in [(1, 0), (2, 2), (3, 1)]:
            for tables in product(permutations(range(n)), repeat=1 << d):
                for x in range(n):
                    u = x
                    for layer in tables:
                        u = layer[u]
                    for z in range(n):
                        bits = list(permute.commands(tables, x, z))
                        self.assertEqual(len(bits), permute.size(n, d))
                        self.assertEqual(actions(bits)[2] == 2, u == z)
                        self.assertEqual(actions(bits[:-1])[2] != 2, u == z)

    def test_signed_layers(self):
        rng = Random(314)
        for n, d in [(2, 1), (3, 2), (4, 3), (5, 4)]:
            tables = [rng.sample(range(n), n) for _ in range(1 << d)]
            for m, h in product(range(4), repeat=2):
                x = u = rng.randrange(n)
                for layer in tables:
                    u = layer[u]
                p = [u, u, None, (u+1) % n][(m+h) % 4]
                q = [None, u, u, (u+1) % n][(m+h) % 4]
                keys = (permute.pin(n, d, x, p, q, j, mode=m, hue=h)
                        for j in range(permute.size(n, d)-1))
                undo = permute.CODES[m][h][2]
                expect = mul(act(m, h) if u == p else ID, act(m, undo) if u == q else ID)
                self.assertEqual(actions(value(tables, k) for k in keys), expect)

    def test_large_addresses(self):
        n, d = 2**32, 32
        length = permute.size(n, d)
        self.assertGreater(length, 2**1024)
        for j in (0, 2, length//5, length//2, length-17, length-1):
            k = permute.command(n, d, 0, n-1, j)
            if isinstance(k, int):
                self.assertIn(k, (0, 1))
            else:
                self.assertTrue(all(0 <= i < n for i in k))

    def test_invalid(self):
        for tables in ([], [()], [(1, 1)], [(0, 1)]*3, [(0, 1), (0,)]):
            with self.assertRaises(ValueError):
                list(permute.commands(tables, 0, 0))
        for j in (-1, permute.size(3, 2)):
            with self.assertRaises(ValueError):
                permute.command(3, 2, 0, 1, j)

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_raw_cell(self):
        for tables, x, z, accept in permute.examples():
            _, tick, site, bit = matrix.run(permute.commands(tables, x, z))
            self.assertEqual((tick, site, bit), (616992, -255369, accept))

    @skipUnless(EXE.is_file() and getenv("RULE30_PERMUTE"), "set RULE30_PERMUTE=1 and build orbit_fast")
    def test_stationary(self):
        for tables, x, z, accept in permute.examples():
            _, limit, hit = graph_alarm.watch(permute.commands(tables, x, z))
            self.assertEqual(hit, limit-48 if accept else None)
