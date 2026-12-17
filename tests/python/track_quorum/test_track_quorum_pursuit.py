import unittest
from itertools import product

from research.track_quorum.overview.track_quorum import rows
from research.track_quorum.pursuit.track_quorum_pursuit import conflicts, excluded, shield, survey


class TestPursuit(unittest.TestCase):
    def test_repeated_trials(self):
        for args, expected in [
            ((4, 2, 32), (1341, 22, (-2, -1), 3)),
            ((2, 3, 16), (2136, 15, (1, 0, 1), 3)),
        ]:
            results = survey(*args)
            r, k, p = args
            self.assertEqual(len(results), p * (2 * r + 1) ** k)
            for (m, _), first in results.items():
                self.assertEqual(set(first), set(range(1 << k)))
                self.assertTrue(all((t - 64 - k + 1) % m == 0 for t in first.values()))
            latest = max((t, m, s, w) for (m, s), z in results.items() for w, t in z.items())
            self.assertEqual(latest, expected)
            t, m, sites, word = latest
            earlier = survey(*args, limit=t - 64 - k + 1)
            self.assertNotIn(word, earlier[m, sites])

    def test_uniform_rows(self):
        record = list(rows(-4, 9, 1537))
        self.assertEqual([record[t] for t in (1243, 1244, 1245, 1536)], [511, 0, 0, 511])

    def test_selector(self):
        sites = shield(2200)
        self.assertEqual(set(sites), {0, 1})
        raw = "".join(str((bits >> i) & 1) for bits, i in zip(rows(0, 2, 2200), sites))
        self.assertNotIn("11", raw)
        self.assertTrue(all(w in raw[64:] for w in ("00", "01", "10")))
        short = shield(32)
        repeated = "".join(str((bits >> short[t % 32]) & 1)
                           for t, bits in enumerate(rows(0, 2, 2200)))
        self.assertIn("11", repeated[64:])

    def test_local_rule(self):
        # If the selector sees a one, both candidates are high. The east
        # candidate is then low at the next tick, whatever the outer bits.
        for a, b, c, d in product([0, 1], repeat=4):
            left, right = a ^ (b | c), b ^ (c | d)
            self.assertFalse((b, c)[b] and (left, right)[left])

    def test_period_conflicts(self):
        west, east = conflicts()
        self.assertTrue(all(excluded(west, east, p) for p in range(2, 10001)))
        self.assertFalse(excluded(west, east, 1))
        self.assertFalse(excluded(west, east, 11385))
        data = list(rows(0, 2, 11386))
        for t in range(64, 11385):
            if (west >> t) & 1:
                self.assertEqual((data[t], data[t + 1]), (1, 3))
            if (east >> t) & 1:
                self.assertEqual((data[t], data[t + 1]), (2, 3))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            conflicts(64)
        with self.assertRaises(ValueError):
            excluded(1, 0, 0)
        with self.assertRaises(ValueError):
            shield(0)
        for args in [(-1, 2, 3), (1, 0, 1), (0, 2, 0), (1, 2, 1, -1)]:
            with self.assertRaises(ValueError):
                survey(*args)


if __name__ == "__main__":
    unittest.main()
