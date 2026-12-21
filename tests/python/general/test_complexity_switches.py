from itertools import product
from pathlib import Path
from random import Random
from re import findall
from unittest import TestCase, skipUnless

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_finger as finger
from research.general.complexity import matrix, permute, switches
from research.general.orbits.orbits import EXE


def run(bits, k=2):
    for b in bits:
        k = finger.UPDATE[b][k]
    return k


def follow(topology, bits, x):
    for (a, b), on in zip(topology, bits, strict=True):
        if on:
            x = b if x == a else a if x == b else x
    return x


class SwitchesTest(TestCase):
    def test_codes(self):
        stored = []
        for m, h in product(range(4), repeat=2):
            _, image, inv, _ = permute.CODES[m][h]
            actions = ["01234", image, permute.CODES[m][inv][1]]
            for a, b in product(range(3), repeat=2):
                word = switches.CODES[4*m+h][3*a+b]
                self.assertEqual(len(word), 13)
                stored.append(sum("01p".index(c) << (2*j) for j, c in enumerate(word)))
                for v, i in product(range(2), range(5)):
                    out = run(map(int, word.replace("p", str(v))), i)
                    self.assertEqual(out, int(actions[b if v else a][i]))
        lean = Path(__file__).resolve().parents[3] / "Rule30/ComplexityPermuteGate.lean"
        self.assertEqual(stored, [int(x, 16) for x in findall(r"0x[0-9a-f]+", lean.read_text())])

    def test_cost(self):
        for n in (1, 3, 7, 2**80):
            for d in range(60):
                self.assertLessEqual(switches.units(n, d), 27 << (d*(d+1)//2))
                self.assertLessEqual(switches.size(n, 1 << d), permute.size(n, d))
        self.assertEqual(switches.size(16, 4), 950)

    def test_cover(self):
        edges = [(0, 4), (4, 1), (7, 5), (2, 0), (4, 2), (5, 3), (4, 6), (6, 0)]
        net = switches.Network(100, edges, 0, 6)
        for p, q in [(0, 6), (1, 1), (None, 5), (None, None)]:
            support = net.candidates(0, 3, p, q)
            self.assertEqual(len(set(support)), len(support))
            self.assertLessEqual(len(support), 10)
            for bits in product(range(2), repeat=8):
                for x in range(8):
                    if follow(edges, bits, x) in (p, q):
                        self.assertIn(x, support)

    def check(self, n, edges, x, z):
        net = switches.Network(n, edges, x, z)
        keys = [net.command(j) for j in range(net.length)]
        for bits in product(range(2), repeat=len(edges)):
            expected = follow(edges, bits, x) == z
            commands = [bits[k.index] if isinstance(k, switches.Enable) else k for k in keys]
            self.assertEqual(run(commands) == 2, expected)
            self.assertEqual(run(commands[:-1]) != 2, expected)

    def test_shapes(self):
        rng = Random(630)
        for n in (1, 2, 3, 5, 31):
            for d in (0, 1, 2, 3, 4):
                edges = [(rng.randrange(n), rng.randrange(n)) for _ in range(d)]
                self.check(n, edges, rng.randrange(n), rng.randrange(n))
        self.check(100, [(0, 1), (1, 3), (5, 3), (2, 4), (5, 4), (4, 0)], 0, 4)
        self.check(16, [(0, 7), (7, 12), (12, 6), (6, 1)], 0, 1)

    def test_direct_large(self):
        # The topology has 4,096 switches. No intermediate layer is evaluated.
        w = switches.Network(10**12, [(i, i+1) for i in range(4096)], 0, 4096)
        self.assertGreater(w.length, 2**80)
        for j in (0, 5, 19, w.length//19, w.length//2, w.length-1):
            key = w.command(j)
            if isinstance(key, switches.Enable):
                self.assertIn(key.index, range(4096))
            else:
                self.assertIn(key, (0, 1))

    def test_reject(self):
        with self.assertRaises(ValueError):
            switches.Network(2, [(0, 2)], 0, 1)
        w = switches.Network(2, [(0, 1)], 0, 1)
        with self.assertRaises(IndexError):
            w.command(w.length)
        with self.assertRaises(ValueError):
            list(w.stream([0, 1]))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_native(self):
        w = switches.Network(1000001, [(0, 1000000), (1000000, 1)], 0, 1)
        for bits in product(range(2), repeat=2):
            _, tick, site, raw = matrix.run(w.stream(bits))
            self.assertEqual((tick, site, raw), (711912, -294653, all(bits)))
