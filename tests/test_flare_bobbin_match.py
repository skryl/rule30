import unittest
from itertools import product

from research.flare.bobbin_match.flare_bobbin_match import PERIOD, install, lengths, replay, tape


class BobbinMatch(unittest.TestCase):
    def test_addresses(self):
        self.assertEqual(len(PERIOD), 143)
        for i, j in product(range(3), repeat=2):
            w = tape(i, j)
            x = install(w)
            l, r = lengths(w)
            self.assertEqual((l, r), (5**(2*i+1)-1, 5**(2*j+1)-1))
            self.assertEqual(x.start, 9)
            self.assertEqual(x.data[143*(l+r+1):], w)
            changed = {k for k, b in enumerate(x.data[:-len(w)]) if b != PERIOD[k % 143]}
            self.assertEqual(changed,
                             {143*l+14, 143*r+11, 143*r+12, 143*r+18, 143*r+23})

    def test_independent_lengths(self):
        self.assertEqual(lengths(""), (0, 0))
        self.assertEqual(lengths("000000010000000"), (0, 2))
        self.assertEqual(lengths("0100000010"), (2, 0))
        self.assertEqual(lengths("01000000001000111"), (1, 1))
        with self.assertRaises(ValueError):
            install("x")
        with self.assertRaises(ValueError):
            tape(-1, 1)

    def test_trajectories(self):
        cases = {(0, 0): (53, 1271), (0, 1): (645, None), (1, 0): (869, None),
                 (1, 1): (1773, 35591)}
        for backend in ("auto", "python"):
            for (i, j), (at, t) in cases.items():
                with self.subTest(i=i, j=j, backend=backend):
                    r = replay(i, j, backend=backend)
                    self.assertEqual((r.source_command, r.first_00_end), (at, t))
                    self.assertEqual(r.shield_at_9, i != j)
                    if i == j:
                        self.assertEqual(r.source, "empty")
                        self.assertEqual(r.packets_through_97, (62, 97))
                        self.assertEqual(r.spatial, t+1)
                    else:
                        self.assertEqual(r.source, "permanent")
                        self.assertIsNone(r.spatial)
