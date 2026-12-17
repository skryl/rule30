"""Exercise both directions of the physical command at site five."""
import unittest

from research.general.lamp_miss import lamp_miss as miss, miss_ranks


class TestLampMiss(unittest.TestCase):
    def test_empty(self):
        reads = miss.replay(3, 96, "python")
        self.assertEqual([r.tick for r in reads], [9, 11, 33, 37, 53, 67, 89, 93])
        self.assertEqual([r.tick for r in reads if r.changed], [9, 37, 53, 67, 93])
        self.assertEqual([(r.gate, r.next_start) for r in reads if r.changed],
                         [(23, 33), (47, 49), (63, 73), (79, 89), (103, 105)])
        self.assertEqual([miss.comparison(3, r, "python") for r in reads],
                         [25, 25, 57, 57, 65, 81, 113, 113])

    def test_all_slots(self):
        for bit, words in enumerate(((31, 123, 448, 11), (35, 24, 23, 59))):
            for t, word in zip(miss.SLOTS, words):
                self.assertEqual(tuple(miss.edges(word, bit)), (t,))
                readings = miss.replay(word, 5, "python")
                self.assertEqual([r.tick for r in readings if r.changed], [t])
                r = next(r for r in readings if r.changed)
                self.assertEqual((r.previous, r.value), (1-bit, bit))
                self.assertEqual(miss.comparison(word, r, "python"), 25-8*bit)

    def test_taps(self):
        self.assertEqual([len(miss.TABLE[t]) for t in miss.SLOTS], [176, 172, 64, 112])
        for word in (3, 19, 31):
            rows = miss.fifth.observe(word, 0, 120, "python")
            for row in rows:
                # Remove every nontap, including the controlled site.
                blank = row[:3] + "????" + row[7:11] + "?" + row[12:19] + "?"
                self.assertEqual(miss.socket(row), miss.socket(blank))

    def test_long_orbits(self):
        for word in (0, 3, 19, 1139, (1 << 132)+7):
            readings = miss.replay(word, 2500, "python")
            self.assertEqual({(r.phase, r.value) for r in readings if r.changed},
                             {(t, b) for t in miss.SLOTS for b in (0, 1)})
            for r in readings[::7]:
                self.assertEqual(abs(miss.comparison(word, r, "python")-r.next_start), 8)

    def test_entire_cone(self):
        self.assertEqual(miss.exhaustive(), (660, 619))

    def test_certificate(self):
        trees = miss_ranks.stored()
        self.assertEqual(miss_ranks.verify(trees), 13064)
        with self.assertRaises(ValueError):
            miss_ranks.verify([1] + trees[1:])

    def test_domain(self):
        with self.assertRaises(ValueError):
            miss.replay(3, -1)
        with self.assertRaises(ValueError):
            miss.replay(1, 8)


if __name__ == "__main__":
    unittest.main()
