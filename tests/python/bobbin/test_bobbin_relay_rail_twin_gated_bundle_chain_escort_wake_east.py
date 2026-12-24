"""All short two-cell trajectories, edge displacement and absolute phases."""

from itertools import product
from random import Random
from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_wake_east import (
    address, dimensions, location, recover,
)


class TestEscortWakeEast(TestCase):
    def test_walk(self):
        random = Random(30)
        for n in (0, 1, 2, 4, 6, 63, 64, 65, 257):
            width = 4*n+2
            bits = "".join(random.choice("01") for _ in range(width))
            cone = [bits]
            for _ in range(n):
                x = cone[-1]
                cone.append("".join(str((30 >> int(x[j:j+3], 2)) & 1)
                                    for j in range(len(x)-2)))
            paths = (product((0, 1), repeat=n) if n <= 6 else
                     [tuple(random.randrange(2) for _ in range(n))])
            for moves in paths:
                pairs = []
                site = 2*n
                for trace, move in zip(cone, (*moves, 0)):
                    pairs.append(trace[site:site+2])
                    site -= 1+move
                self.assertEqual(recover(pairs, moves), bits[n:2*n+1][::-1])

    def test_motion(self):
        for g, d in [(5, 1), (25, 3), (1191078146, 4314)]:
            width, duration, speed = dimensions(g, d)
            for i in (0, 500, 501, 51387):
                for k in (i, 2*i, 10**20):
                    initial = 12186+2932*max(0, d*i-500)
                    e = address(g, d, i, k)
                    self.assertEqual(e, initial+width*k)
                    self.assertEqual(address(g, d, i, k+3*i)-e, 3*i*width)
                    self.assertEqual(location(g, d, i, k, 15, duration*k),
                                     15*d*i + e + 15 - speed*k)
                    track = [location(g, d, i, k, 15, duration*k+t) for t in range(35)]
                    self.assertEqual({x-y for x, y in zip(track, track[1:])}, {0, 1})

    def test_invalid(self):
        for pairs, path in [([], []), (["00"], [0]), (["00", "10"], [2]), (["10x"], [])]:
            with self.assertRaises(ValueError):
                recover(pairs, path)
        with self.assertRaises(ValueError):
            address(5, 1, 0, -1)


if __name__ == "__main__":
    main()
