"""The advance warning, stored old bit and four possible settings of two writes."""
import unittest

from research.general.lamp_twice import lamp_twice as twice
from research.general.lamp_fifth import lamp_fifth as fifth


class TestLampTwice(unittest.TestCase):
    def test_empty(self):
        hits, misses = twice.watch(3, 160, "python")
        self.assertEqual(hits, [15, 55, 71, 111, 159])
        self.assertEqual(misses, [7, 47, 103, 127])
        p = twice.replay(3, 23, "python")
        self.assertEqual((p.first, p.second, p.changes), (5, 15, (("1", "0"), ("0", "1"))))
        self.assertEqual([s.flips for s in p.settings], [(5,), (5, 15), (15,), ()])
        self.assertEqual([s.next_start for s in p.settings], [25, 25, 25, 33])
        p = twice.replay(3, 79, "python")
        self.assertEqual((p.first, p.second, p.registers), (60, 71, ("00", "11")))

    def test_all_hits(self):
        for word in (0, 3, 19, 1139, 2227, (1 << 74)+7):
            hits, _ = twice.watch(word, 1400, "python")
            self.assertEqual([t+8 for t in hits if t >= 15], fifth.hits(word, 1408, "python"))
            for tick in hits:
                if tick < 15:
                    continue
                p = twice.replay(word, tick+8, "python")
                self.assertEqual(p.second, tick)
                self.assertTrue(all(x != y for x, y in p.changes))
                for s in p.settings:
                    self.assertEqual(s.open_gate, s.keep_first)
                    self.assertEqual(s.alarm, s.keep_first and s.keep_second)
                    self.assertEqual(s.next_start, tick+(18 if s.alarm else 10))

    def test_recovery_and_dates(self):
        for x, d in ((312, 1), (4375, 3), (235, 4), (291, 5), (135, 7)):
            self.assertEqual(twice.replay(x, 23, "python").first, d)

    def test_literal_warning(self):
        # Both settings of the second cell for each enabled row, even misses.
        for word in (0, 3, 19):
            hits, misses = twice.watch(word, 512, "python")
            for t in hits+misses:
                real = fifth.observe(word, t-1, 20, "python")
                copy = fifth.trial(word, t-1, 20, (1,), "python")
                self.assertEqual(real[1][10], real[0][11])
                self.assertNotEqual(fifth.alarm(real[9]), fifth.alarm(copy[9]))
                for rows in (real, copy):
                    self.assertEqual(fifth.alarm(rows[9]), rows[1][11] != real[0][11])
                    self.assertEqual(rows[2][7:9], "11")
                    self.assertEqual(fifth.clocked(rows[11]), not fifth.alarm(rows[9]))
                    if fifth.alarm(rows[9]):
                        self.assertTrue(fifth.clocked(rows[19]))

    def test_tap_lower_bound(self):
        seen = set()
        for a, b in ((1039, 1035), (2328, 2327), (551, 515), (8071, 6631)):
            diff = fifth.advance(a, 0, 7) ^ fifth.advance(b, 0, 7)
            sites = {i for i in range(diff.bit_length()) if diff >> i & 1}
            self.assertTrue(sites)
            self.assertFalse(sites & seen)
            seen.update(sites)
            self.assertTrue(twice.warning(fifth.observe(a, 7, 1, "python")[0]))
            self.assertFalse(twice.warning(fifth.observe(b, 7, 1, "python")[0]))
        self.assertEqual(fifth.advance(8, 0, 7), fifth.advance(128, 0, 3))
        self.assertTrue(twice.warning(fifth.observe(8, 7, 1, "python")[0]))
        self.assertFalse(twice.warning(fifth.observe(128, 3, 1, "python")[0]))

    def test_entire_cone(self):
        self.assertEqual(twice.exhaustive(), {1: 4608, 3: 13824, 4: 32448, 5: 24032, 7: 45952})

    def test_domain(self):
        for word, t in ((3, 7), (3, 24), (2, 23)):
            with self.assertRaises(ValueError):
                twice.replay(word, t, "python")
        with self.assertRaises(ValueError):
            twice.watch(3, -1)


if __name__ == "__main__":
    unittest.main()
