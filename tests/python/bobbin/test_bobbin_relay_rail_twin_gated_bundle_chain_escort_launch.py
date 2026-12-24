"""Checks of the literal stock, causal strides and command encoding."""

from random import Random
from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_launch import (
    View, check_paths, key, probe, stock,
)


class TestEscortLaunch(TestCase):
    def test_stationary(self):
        for g, lines in ((6, ((4, 3), None)), (12, ((5, 3), (6, 4), None))):
            for r, (row, cells, result) in enumerate(stock(g, lines)):
                self.assertEqual(row[408], int(lines[r] is None))
                self.assertEqual(result, (r, *lines[r]) if lines[r] is not None else None)
                self.assertTrue(all(t <= 113000*g and p == 408 for t, p, _ in cells))
                self.assertEqual(key(g, len(lines), cells.pop), result)
                self.assertEqual(cells, {})

    def test_order(self):
        rng = Random(151885)
        for r in range(15):
            d = 15*rng.getrandbits(84)+r
            t, site, size = probe(d)
            self.assertEqual((t%15, site, size), (0, 408, 1))
            self.assertLessEqual(d, t)
            self.assertLessEqual(t, d+127)
            self.assertLess(t, probe(d+1687)[0])

    def test_contact(self):
        rng = Random(161)
        for _ in range(120):
            g = rng.randint(6, 40)
            d = rng.randint(2, g)
            i = rng.randint(1, 150)
            a, b = rng.randint(2, g), rng.randint(3, g)
            n = a*(i//d)+b
            span = (d-1)*i+n
            p = View(15*((8229*g-1)*span+i-n), 181116*g*span)
            self.assertEqual(check_paths(g, d, i, a, b), p)

    def test_surrogate(self):
        # This table supplies samples directly, without evolving a row.
        g, d = 1197713666, 4326
        a, b, r = 6571, 14, 11
        pos = {probe(21796*(a+1)), probe(90558*g+21796*(d*(b-1)+1))}
        off = probe(45279*g+1687*(1+a*r))

        def read(p):
            return int(p in pos or (45279*g <= p[0] < 90558*g and p != off))

        self.assertEqual(key(g, d, read), (r, a, b))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            probe(-1)
        with self.assertRaises(ValueError):
            key(3, 4, lambda _: 0)
        with self.assertRaises(ValueError):
            key(6, 2, lambda _: 0)
        with self.assertRaises(ValueError):
            key(6, 2, lambda p: int(p[0] > 0))


if __name__ == "__main__":
    main()
