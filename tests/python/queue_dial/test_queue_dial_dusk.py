import unittest

from research.queue_dial.dusk.queue_dial_dusk import replay, seed, transform, trial, veil


class Dusk(unittest.TestCase):
    def test_taps(self):
        _, a, b, taps = replay(1)
        self.assertEqual(taps, (30, 28, 27, 25, 24, 16, 15, 13, 9, 7, 5))
        self.assertEqual(a.phase, b.phase)
        self.assertEqual(a.phase.bit_length(), 217)
        self.assertEqual((a.head, b.head), (0, 1))
        self.assertEqual(seed(a.initial).left, seed(b.initial).left)
        self.assertEqual(seed(b.initial).start, -78)

    def test_generated(self):
        for r in range(1, 11):
            a, b = [trial(r, m) for m in (0, 1)]
            self.assertEqual(transform(a.initial), transform(b.initial))
            self.assertEqual(a.masked, b.masked)
            self.assertEqual(len(a.initial), 30*r)
            self.assertEqual(len(a.generated), 9*r)
            self.assertNotEqual(a.generated, b.generated)
            self.assertEqual(a.phase, b.phase)
            self.assertEqual(veil(1, 30*r, b.masked), b.generated)

    def test_wide_orbit(self):
        _, a, _, taps = replay(4)
        self.assertEqual(taps[0], len(a.initial))
        self.assertTrue(all(i > j for i, j in zip(taps, taps[1:])))
