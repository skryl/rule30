import unittest

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_cycle_port as port


class PortTest(unittest.TestCase):
    def test_lap(self):
        for seed in (1, 185):
            p = port.packets(seed, 1, carry=True)
            self.assertEqual((p.ray, p.size, p.duration), (3, 4, 33))
            i, inverse = port.transfer(p)
            self.assertTrue(p.choice(i))
            self.assertEqual(set(inverse), set(range(8)))
            self.assertTrue(all((a ^ b) & 1 for a, b in enumerate(inverse)))

    def test_literal(self):
        p = port.packets(185, 1)
        i, j = port.gate(p)
        self.assertEqual(p.header(i) ^ p.header(j), 1 << p.ray)
        self.assertEqual(p.caller(i), p.caller(i+1))
        self.assertNotEqual(p.caller(i), p.caller(j))

    def test_direct(self):
        p = port.packets(185, 1)
        for d in (0, 3, 7, 493):
            v = port.trace(p, 3, d, commands=4)[1]
            self.assertEqual(v, port.trace(p, 3, d, commands=4, backend="python")[1])

    def test_permutation(self):
        stations, maps = port.levels(185, 1, 3)
        self.assertEqual(stations, (4, 6, 7))
        self.assertEqual(len(maps), 4)
        self.assertTrue(all(sorted(p) == list(range(8)) for p in maps))
        self.assertTrue(any((p[0] ^ q[0]) & 1 for p, q in zip(maps, maps[2:])))

    def test_bounds(self):
        p = port.packets(185, 0)
        with self.assertRaises(ValueError):
            port.trace(p, 0, 4, width=2)
        with self.assertRaises(ValueError):
            port.levels(185, 0, 0)
        with self.assertRaises(ValueError):
            port.gate(p)
