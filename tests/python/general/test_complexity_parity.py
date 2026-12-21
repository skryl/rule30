from itertools import product
from random import Random
from unittest import TestCase, skipUnless

from research.general.complexity import parity
from research.general.orbits.orbits import EXE
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_finger as finger


def apply(commands, i):
    for b in commands:
        i = finger.UPDATE[int(b)][i]
    return i


class ParityTest(TestCase):
    def test_tables(self):
        for word, perm, subs in parity.CODES:
            self.assertEqual(len(word), 10)
            self.assertEqual(word.count("X"), 2)
            self.assertEqual(sorted(perm), list("01234"))
            for i in range(5):
                self.assertEqual(apply(word.replace("X", "0"), i), i)
                self.assertEqual(apply(word.replace("X", "1"), i), int(perm[i]))
                self.assertEqual(int(perm[int(perm[i])]), i)
                for x, y in product(range(2), repeat=2):
                    j = i
                    for m, value in zip(subs, (x, y)*3, strict=True):
                        if value:
                            j = int(parity.CODES[m][1][j])
                    self.assertEqual(j, int(perm[i]) if x and y else i)

    def check(self, n, d, x, z, edges):
        observed = apply(parity.commands(n, d, x, z, edges), 2)
        self.assertEqual(observed == 2, parity.ways(n, d, x, z, edges) % 2 == 1)

    def test_all_tiny_graphs(self):
        pairs = list(product(range(2), repeat=3))
        for mask in range(256):
            edges = {e for j, e in enumerate(pairs) if mask >> j & 1}
            self.check(2, 1, 0, 1, edges)

    def test_deeper(self):
        rng = Random(29)
        for n, d in [(1, 0), (3, 2), (2, 3), (4, 1)]:
            for _ in range(4):
                edges = {p for p in product(range(1 << d), range(n), range(n)) if rng.randrange(2)}
                self.check(n, d, rng.randrange(n), rng.randrange(n), edges)

    def test_large_address(self):
        count = parity.size(2**64, 64)
        self.assertEqual(parity.command(2**64, 64, 0, 7, count-1), 0)
        addr = [parity.command(2**64, 64, 0, 7, i) for i in range(count-11, count-1)]
        self.assertEqual([x for x in addr if isinstance(x, tuple)], [(2**64-1, 2**64-1, 7)]*2)
        for i in (-1, count):
            with self.assertRaises(ValueError):
                parity.command(2**64, 64, 0, 7, i)

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_cone(self):
        for two in (False, True):
            _, t, z, bit = parity.predict(2, 1, 0, 1, parity.demo(two))
            self.assertEqual((t, z, bit), (820392, -339549, int(not two)))
