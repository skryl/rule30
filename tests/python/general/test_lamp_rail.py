"""The same physical XOR controls actual motion and a stationary literal."""
import unittest

from research.general.lamp_rail import lamp_rail as rail


class TestRail(unittest.TestCase):
    def test_prefix_tables(self):
        self.assertEqual(rail.exhaustive(), {
            (1, 0): 848, (1, 1): 176, (3, 0): 176, (3, 1): 80,
            (5, 0): 661, (5, 1): 363})

    def test_opening_excludes_operands(self):
        for phase, t in rail.PHASE.items():
            for a, b, address in rail.product("01", "01", range(16)):
                row = "0"*11 + phase + "0"*4 + a + "000" + b + f"{address:04b}"
                self.assertEqual(rail.opening(row), t)
                for i in (19, 20, 21):
                    self.assertIsNone(rail.opening(row[:i]+"1"+row[i+1:]))

    def test_changed_control(self):
        words, pairs = rail.replay(rail.seed(3), 256, "python")
        self.assertEqual((len(words), len(pairs)), (193, 42))
        self.assertEqual(words[:2], [rail.Write(0, 3, 0, 1, 0, 0), rail.Write(8, 3, 0, 1, 7, 1)])
        self.assertEqual(pairs[:6], [0, 5, 12, 18, 22, 29])
        self.assertEqual([w.literal for w in words if w.low][:4], [16, 56, 72, 112])

    def test_both_polarities(self):
        row = rail.seed(3)
        words, _ = rail.replay(row, 24, "python")
        seen = set()
        for w in words:
            answers = rail.compare(row, w, "python")
            if not w.low:
                continue
            seen.add(w.b)
            table = dict(zip(rail.SETTINGS, answers))
            for a in (0, 1):
                for c in (0, 1):
                    self.assertEqual(table[a, w.b, c], c)
            self.assertEqual(table[w.a, w.b ^ 1, 0], 0)
            self.assertEqual(table[w.a ^ 1, w.b, 0], 0)
        self.assertEqual(seen, {0, 1})

    def test_other_orbits(self):
        for x in (0, 19, 23, 31, (1 << 517)+7):
            words, pairs = rail.replay(rail.seed(x), 400, "python")
            self.assertTrue(pairs)
            self.assertTrue(all(w.a != w.b for w in words if w.low))

    def test_remote_literal(self):
        row, words, pairs = rail.remote(0, 6, 1, 0, 1, 32, "python")
        self.assertEqual(pairs[:3], [1, 8, 12])
        w = next(w for w in words if w.low)
        self.assertEqual((w.tick, w.literal, w.start+15), (4280, 4287, 4294))
        self.assertEqual(rail.compare(row, w, "python"), (0, 0, 0, 1, 0, 0, 0, 1))
        _, words, pairs = rail.remote(0, 6, 1, 1, 1, 256, "python")
        self.assertFalse(words)
        self.assertFalse(pairs)

    def test_remote_both_stations(self):
        for gate, a, b in ((0, 0, 1), (15, 0, 1), (8, 1, 1), (7, 1, 1)):
            _, _, pairs = rail.remote(2, gate, a, b, 0x5A5, 192, "python")
            self.assertEqual(bool(pairs), bool((gate >> (a+2*b)) & 1))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            rail.replay(rail.seed(3), 0)
        with self.assertRaises(ValueError):
            rail.remote(0, 2, 1, 0, 1, 0)


if __name__ == "__main__":
    unittest.main()
