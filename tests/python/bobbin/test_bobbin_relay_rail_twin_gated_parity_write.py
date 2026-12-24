"""Direct comparisons across counts and a finite test of the local alternative."""

from itertools import product
import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_write as write


class WriteTests(unittest.TestCase):
    def test_local(self):
        # Index 0 is q-1, index 1 is q. Allow arbitrary boundary streams.
        # If a split at q+1 never occurs, one must occur at q+2.
        for a, b, c, d in product(range(2), repeat=4):
            for drive, east in product(range(32), range(16)):
                x, y = (a, b), (c, d)
                for r in range(5):
                    f, g = drive >> r & 1, east << 1 >> r & 1
                    u, v = x
                    w, z = y
                    x = u ^ (f | g), v ^ (u | f)
                    y = w ^ (1-f | g), z ^ (w | 1-f)
                    if u == w and x[0] != y[0]:
                        self.assertEqual(g, 0)
                        break
                    if u == w and v == z and x[1] != y[1]:
                        self.assertEqual(u, 0)
                        break
                else:
                    self.fail("no split")

    def test_observed(self):
        values = (0, 1, 2, 4, 8, 16, 32)
        reports, counts, examples = write.trial(values)
        self.assertEqual(sum(counts.values()), 84)
        taps = (122,)+write.bank.taps(6)[1:]
        phases = write.groups(reports, taps)
        self.assertEqual(set(phases), {(m, k % (1 << m)) for k in values for m in range(1, 6)})
        self.assertEqual(set(examples), set(range(6)))
        for k, key in reports:
            hit = reports[k, key]
            self.assertEqual(hit.tick, 16376+15*k)
            self.assertEqual(hit.cursor, hit.tick-908-(46 if k % 2 else 39))
        for m, row in examples.items():
            pair = row[-1]
            self.assertNotEqual(pair.first, pair.second)
            self.assertIn(pair.target-pair.control, (1, 2))
            if m:
                self.assertLessEqual(pair.elapsed, 10+write.limit(pair.control))
            else:
                self.assertIn(pair.elapsed, (16, 17))

    def test_errors(self):
        with self.assertRaises(ValueError):
            write.limit(120)
        with self.assertRaises(ValueError):
            write.observe(None, 124, 0)
        with self.assertRaises(ValueError):
            write.contrast(None, None, 0, 33)
        with self.assertRaises(ValueError):
            write.contrast(None, None, 1, 122)


if __name__ == "__main__":
    unittest.main()
