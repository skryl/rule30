"""A one-cell route selector preserves the nonlinear result."""

import itertools
import unittest

from research.general.grid_revisit import grid_revisit_fork as fork


class Fork(unittest.TestCase):
    def test_every_route(self):
        for a, b, c, j, h, controller in itertools.product(range(2), repeat=6):
            routes = []
            for m in range(2):
                args = a, b, c, j, h, m
                _, ordinary = fork.replay(*args, controller=controller)
                _, flipped = fork.replay(*args, controller=controller, center=True)
                self.assertEqual(ordinary[:-1], flipped[:-1])
                self.assertEqual(ordinary[-1] != flipped[-1], m != int(ordinary[1]))
                routes.append(ordinary)
            self.assertEqual(routes[0][-1], routes[1][-1])
            self.assertNotEqual(routes[0][2], routes[1][2])

    def test_only_route_cell_changes(self):
        x = fork.install(1, 0, 1, 1, 0, 0)
        y = fork.install(1, 0, 1, 1, 0, 1)
        self.assertEqual([i for i in range(-550, 44) if x[i] != y[i]], [-548])
        with self.assertRaises(ValueError):
            fork.install(0, 0, 1, 2, 0, 0)


if __name__ == "__main__":
    unittest.main()
