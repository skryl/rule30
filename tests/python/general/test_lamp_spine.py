"""A path of fresh writes through every late literal and low return."""
import unittest

from research.general.lamp_spine import lamp_spine as spine, spine_table


class TestSpine(unittest.TestCase):
    def test_all_suffixes(self):
        masks = spine_table.stored()
        self.assertEqual(sum(bool(v) for v in masks), 335)
        self.assertEqual(spine_table.verify(masks), 538)

    def test_table_from_dynamics(self):
        self.assertEqual(spine_table.generate(), spine_table.stored())

    def test_no_payload(self):
        links = spine.replay(3, 250, backend="python")
        self.assertEqual([r.source for r in links[:12]], [1, 4, 8, 7, 5, 1, 5, 1, 3, 4, 4, 5])
        self.assertEqual([r.write_tick for r in links[:7]], [26, 40, 48, 56, 63, 71, 79])
        self.assertEqual([r.bit for r in links[:7]], [1, 1, 0, 1, 0, 1, 0])
        self.assertEqual([r.tick for r in links if r.hit][:3], [56, 72, 112])
        self.assertEqual(sum(r.hit for r in links), 48)
        self.assertEqual({r.source for r in links}, {1, 3, 4, 5, 6, 7, 8, 9})
        for a, b in zip(links, links[1:]):
            self.assertEqual(a.receiver, b.source)
            self.assertEqual(a.upcoming, b.hit)
            self.assertTrue(a.tick+2 <= a.write_tick <= b.tick)

    def test_rejoin_from_any_hit(self):
        full = spine.replay(3, 48, backend="python")
        for join, k in ((16, 0), (17, 5), (56, 5), (57, 7), (72, 7), (90, 12)):
            self.assertEqual(spine.replay(3, 48-k, join, "python"), full[k:])

    def test_other_rows(self):
        for word in (0, 19, 31, (1 << 97)+3):
            turns = spine.replay(word, 256, 17, "python")
            self.assertTrue(any(r.hit for r in turns))
            self.assertTrue(all(r.hit == (r.receiver == 1) for r in turns))
            self.assertTrue(all(3 <= r.source <= 5 for r in turns if r.hit))

    def test_remote_station(self):
        turns = spine.remote(0, 6, 1, 0, 1, 32, backend="python")
        self.assertEqual(turns[0].tick, 4295)
        self.assertEqual([r.source for r in turns[:8]], [1, 6, 8, 7, 4, 3, 5, 1])
        self.assertEqual(spine.remote(0, 6, 1, 0, 1, 25, 4343, "python"), turns[7:])
        self.assertEqual(spine.remote(0, 6, 1, 1, 1, 32, backend="python"), [])
        long = spine.remote(3, 15, 1, 1, 0xCA7, 160, 8807, "python")
        self.assertGreaterEqual(long[0].tick, 8815)
        self.assertTrue(any(r.hit for r in long))

    def test_one_intervention_has_a_different_meaning(self):
        links = spine.replay(3, 6, backend="python")
        # Only the first link's comparison is made. Do not change later senders.
        other = spine.rail.sample(spine.seed(3), 0, 73, "python", ((24, 1),))
        changes = [int(other[w.tick+8][17+w.receiver]) != w.bit for w in links]
        self.assertEqual(changes, [True, True, True, True, True, False])
        self.assertEqual([i for i, row in enumerate(other) if spine.rail.hit(row)], [16, 48])

    def test_invalid_start(self):
        with self.assertRaises(ValueError):
            spine.trace(spine.seed(3), 15, 10, "python")
        with self.assertRaises(ValueError):
            spine.replay(3, 1, -1)
        with self.assertRaises(ValueError):
            spine.remote(0, 6, 1, 0, 1, 0)


if __name__ == "__main__":
    unittest.main()
