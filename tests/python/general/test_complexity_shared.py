from itertools import product
from os import getenv
from random import Random
from unittest import TestCase, skipUnless

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_finger as finger
from research.general.complexity import graph_alarm, route, shared
from research.general.orbits.orbits import EXE


def permutation(bits):
    state = tuple(range(5))
    for bit in bits:
        step = finger.UPDATE[bit]
        state = tuple(step[s] for s in state)
    return state


def follow(tables, x):
    for row in tables:
        if x is None:
            break
        x = row[x]
    return x


class SharedTest(TestCase):
    def test_lengths(self):
        for n, d in product(range(1, 18), range(9)):
            u, w = shared.units(n, d)
            self.assertEqual(n*u+w, 2*n*(3*n+1)**d)
            self.assertEqual(w-u, (n-1)*(2*n)**d)
            self.assertEqual(shared.size(n, d), 10*u+1)
            self.assertEqual(shared.units(n, d, True)[0], sum((3*n)**j for j in range(d+1)))
        self.assertEqual(shared.units(16, 4)[0], 9926176)
        self.assertEqual(shared.size(3, 2, True), 911)

    def test_all_small_graphs(self):
        for n in (2, 3):
            d = n-1
            for f in product([None, *range(n)], repeat=n):
                edges = {(u, y) for u, y in enumerate(f) if y is not None}
                for x, z in product(range(n), repeat=2):
                    row = [z if u == z else y for u, y in enumerate(f)]
                    dest = follow([row]*(1 << d), x)
                    for total in (False, True):
                        if total and None in row:
                            continue
                        data = shared.commands(n, d, x, z, edges, total=total)
                        self.assertEqual(permutation(data)[2] == 2, dest == z)

    def test_mixed_layers_and_every_drive(self):
        rng = Random(101)
        for n, d in [(1, 0), (2, 1), (3, 2), (4, 3)]:
            for total, m in product((False, True), range(6)):
                values = [*range(n)] if total else [None, *range(n)]
                tables = [[rng.choice(values) for _ in range(n)] for _ in range(1 << d)]
                x = rng.randrange(n)
                end = follow(tables, x)
                for z in range(n):
                    def run():
                        for j in range(shared.size(n, d, total)-1):
                            key = shared.pin(n, d, x, z, j, total=total, mode=m)
                            if isinstance(key, int):
                                yield key
                            else:
                                t, a, b = key
                                yield int(tables[t][a] == b)

                    want = route.CODES[m][1] if end == z else '01234'
                    self.assertEqual(permutation(run()), tuple(map(int, want)))

    def test_projected_inputs(self):
        for total in (False, True):
            n, d = 4, 2
            inputs = {shared.command(n, d, 1, 3, j, total=total)
                      for j in range(shared.size(n, d, total))}
            self.assertEqual(inputs, {0, 1, *product(range(3), range(4))})
            n, d = 2**30, 30
            count = shared.size(n, d, total)
            self.assertGreater(count, 2**900)
            for j in (count//7, count//2, count-2, count-1):
                q = shared.pin(n, d, 0, n-1, j, total=total)
                if isinstance(q, int):
                    self.assertIn(q, (0, 1))
                else:
                    self.assertTrue(all(0 <= i < n for i in q))

    def test_invalid(self):
        for edges, total in [([(0, 0), (0, 1)], False), ([], True), ([(2, 1)], False)]:
            with self.assertRaises(ValueError):
                list(shared.commands(2, 1, 0, 1, edges, total=total))
        for args in [(0, 0, 0, 0, 0), (1, -1, 0, 0, 0), (2, 1, 0, 1, -1),
                     (2, 1, 0, 2, 10), (2, 1, 0, 1, shared.size(2, 1))]:
            with self.assertRaises(ValueError):
                shared.pin(*args)

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_orbit(self):
        for y in (0, 1):
            _, tick, site, bit = shared.predict(2, 1, 0, 1, [(0, y)], total=True)
            self.assertEqual((tick, site, bit), (481392, -199249, y))

    @skipUnless(EXE.is_file() and getenv("RULE30_SHARED"), "set RULE30_SHARED=1 and build orbit_fast")
    def test_stationary_alarm(self):
        for y in (0, 1):
            data = shared.commands(2, 1, 0, 1, [(0, y)], total=True)
            _, limit, hit = graph_alarm.watch(data)
            self.assertEqual((limit, hit), (1394686, 1394638 if y else None))
