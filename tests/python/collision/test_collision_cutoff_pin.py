from itertools import product
import os
import unittest

from research.collision.cutoff.collision_cutoff import origin
from research.collision.cutoff_pin.collision_cutoff_pin import replay


class FeedTest(unittest.TestCase):
    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay("", "", "1")

    @unittest.skipUnless(os.getenv("COLLISION_CUTOFF_PIN_FULL"), "native raw trajectory tests")
    def test_every_branch(self):
        for n in range(3):
            words = ["".join(w) for w in product("01", repeat=n)]
            for u, v, p in product(words, repeat=3):
                state = replay(u, v, p)
                self.assertEqual(state.hits, (13572*n+192,) if p == v else ())
                self.assertEqual(len(state.edits), sum(a != b for a, b in zip(u, p)))
                for k, (tick, site) in enumerate(state.pins):
                    self.assertEqual(site-tick, origin(n, k)-644)

    @unittest.skipUnless(os.getenv("COLLISION_CUTOFF_PIN_FULL"), "native raw trajectory tests")
    def test_four_contacts(self):
        ordinary = replay("1011", "1101")
        forced = replay("1011", "1101", "1101")
        self.assertEqual(ordinary.hits, ())
        self.assertEqual(ordinary.edits, ())
        self.assertEqual(forced.hits, (54480,))
        self.assertEqual(forced.edits, forced.pins[1:3])
        self.assertEqual(ordinary.pins[3][0], forced.pins[3][0]+120)
        self.assertEqual(replay("1011", "1011", "1101").hits, ())


if __name__ == "__main__":
    unittest.main()
