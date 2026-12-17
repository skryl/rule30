import itertools
import unittest
from unittest.mock import patch

from research.two_ray.overview.two_ray import State, advance
from research.two_ray.overview.two_ray_columns import Orbit, marker
from research.two_ray.short.two_ray_short import encode, install, observe, replay


class Short(unittest.TestCase):
    def test_two_labels(self):
        for axis, dates in [("X", [0, 2406662, 3346270]), ("Y", [0, 2642896, 8931600])]:
            table = (("dec"+axis, 0, 1), ("halt",))
            state = State(0, 1, 1)
            row = install(encode(table, state))
            self.assertEqual((row.start, len(row.data), row.data[:2]), (-43, 58, "10"))
            path = list(replay(table, state, 3))
            self.assertEqual([t for t, _, _ in path], dates)
            self.assertEqual([z for _, _, z in path], [0, 1, None])
            # A fresh observer has only the finite integer and its evolution.
            with patch.object(State, "step", side_effect=AssertionError), \
                    patch("research.two_ray.short.two_ray_short.encode", side_effect=AssertionError):
                visits = list(observe(Orbit(int(row.data, 2))))
            self.assertEqual([(t, c, z) for t, p, c, z in visits if p == table], path)

    def test_growth(self):
        table = (("incX", 0),)
        state = State(0, 0, 0)
        dates = set()
        for prefix in ("", "10", "10111100101"):
            row = install(encode(table, state), prefix)
            orbit = Orbit(int(row.data, 2))
            path = list(replay(table, state, 4, prefix))
            self.assertEqual(path[-1][1], State(0, 4, 0))
            dates.add(path[-1][0])
            # The newly needed sites actually extend beyond the initial patch.
            n = len(encode(table, path[-1][1]))
            self.assertGreaterEqual(orbit.distance(n-1), len(row.data))
            self.assertNotEqual(orbit.distance(n-1), marker.distance(n-1))
        self.assertEqual(len(dates), 3)

    def test_all_short_continuations(self):
        for k in range(5):
            for v in itertools.product("01", repeat=k):
                p = (("decY", 0, 0),)
                s = State(0, 0, 1)
                path = list(replay(p, s, 2, "".join(v)))
                self.assertEqual([q for _, _, q in path], [0, 1, 1])

    def test_first_match_scalar(self):
        table = (("incX", 0),)
        x = State(0, 0, 0)
        row = install(encode(table, x))
        r = int(row.data, 2)
        path = list(replay(table, x, 2))
        self.assertEqual([t for t, _, _ in path], [0, 14490, 51354])
        mask = (1 << 45)-1
        # Derive each new address from the rightmost raw change without
        # using the column backend. Search all intervening ticks.
        taps = []
        n = len(encode(table, path[-1][1]))
        for j in range(n):
            diff = r ^ advance(r, 1 << j, mask)
            self.assertTrue(diff)
            taps.append((diff & -diff).bit_length()-1)
        for (start, _, _), (target, end, _) in zip(path, path[1:]):
            w = encode(table, end)
            r = advance(r, 15, mask)
            for t in range(start+15, target+1):
                if all((r >> d) & 1 == b for b, d in zip(w, taps)):
                    break
                r = advance(r, 1, mask)
            self.assertEqual(t, target)
            self.assertEqual(tuple((r >> d) & 1 for d in taps[:len(w)]), w)

    def test_arbitrary_columns(self):
        for seed in range(1, 32, 2):
            orbit = Orbit(seed)
            r = seed
            for t in range(256):
                for d in range(19):
                    self.assertEqual(orbit.bit(t, d), (r >> d) & 1)
                r = advance(r, 1, (1 << 19)-1)
        for bad in [0, -1, 2]:
            with self.assertRaises(ValueError):
                Orbit(bad)
