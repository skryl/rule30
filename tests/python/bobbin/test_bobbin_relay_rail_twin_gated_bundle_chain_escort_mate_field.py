"""Check the Mate sensors on two independent shifting layers."""

import unittest

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_mate import (
    PIN, fixture, plus, small, visits, wall,
)


TAPE = (0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1)
W = 543348
A = 370290


def edge(a, t):
    return 408 + (W * (15 * a + 31665) - A * 46414 - (W - A) * t + A - 1) // A


def signal(a, t, x):
    r, offset = divmod(408 + t - x, W)
    ink = TAPE[r % len(TAPE)]
    if offset == 45410:
        return ink
    if offset in (46413, 46414):
        return int(x < edge(a, t) or offset == 46413 + ink)
    return 0


def sample(cell):
    t, x, count = cell
    return "".join(str(signal(4, t, x + j)) for j in range(count))


class PassiveFieldTests(unittest.TestCase):
    def test_observations(self):
        _, expected = fixture()
        for key, value in expected.items():
            self.assertEqual(sample(key), value, key)
        actual = list(visits((small(False), small(True)), sample))
        self.assertEqual(actual, [(PIN, False), (plus(PIN, wall(10, -8)), True)])

    def test_boundary(self):
        for front in (0, 1, 4, 10**25):
            for t in (0, 65567, 370290, 10**60):
                x = edge(front, t)
                for i in (x-1, x):
                    self.assertEqual(i < x, W*t + A*46414 < A*(408+t-i) + W*(15*front+31665))
                self.assertIn(edge(front, t+1)-x, (-1, 0))

    def test_guard(self):
        for r in (0, 1, 10, 11, 10**36):
            for front in (0, 7, 10**17):
                t = A*r + 15*front + 31665
                x = 408 + t - W*r - 46414
                self.assertEqual([signal(front, t-15, x-15+i) for i in range(2)], [1, 1])
                b = TAPE[r % len(TAPE)]
                self.assertEqual([signal(front, t, x+i) for i in range(2)], [b, 1-b])


if __name__ == "__main__":
    unittest.main()
