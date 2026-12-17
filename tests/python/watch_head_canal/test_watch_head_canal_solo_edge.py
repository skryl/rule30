import unittest

from research.watch_head_canal.solo_edge import watch_head_canal_solo_edge as edge


class EdgeTests(unittest.TestCase):
    def test_frames(self):
        self.assertLess(edge.SOURCE, 1 << 342)
        self.assertLess(edge.GATE, 1 << 152)
        for word in (edge.SOURCE, edge.GATE):
            self.assertEqual(word % (1 << 92), edge.SOCKET)
        with self.assertRaises(ValueError):
            edge.replay(1, change=439)

    @unittest.skipUnless(edge.EXE.is_file(), "make orbit_fast")
    def test_controls(self):
        for engine in ("scalar", "auto"):
            for suffix in ("", "010111010000"*63):
                for value in (0, 1):
                    for t in (0, 396, 440):
                        r = edge.replay(value, suffix=suffix, backend=engine, change=t)
                        self.assertEqual(r.first, (1-value) ^ int(t == 396))
                        self.assertEqual(r.second, value ^ int(bool(t)))
                        self.assertEqual(r.exit_tick, 605 if r.second else 638)
                        self.assertEqual(r.alarm, None if r.second else 1376)

    @unittest.skipUnless(edge.EXE.is_file(), "make orbit_fast")
    def test_observations(self):
        left = edge.replay(0, suffix="1"*500, backend="scalar")
        right = edge.replay(1, suffix="0010"*190)
        self.assertEqual(len(left.snapshots), 41)
        self.assertEqual(left.snapshots, right.snapshots)
        self.assertNotEqual(left.alarm, right.alarm)
        self.assertNotEqual(left.second, right.second)

    @unittest.skipUnless(edge.EXE.is_file(), "make orbit_fast")
    def test_phases(self):
        for site in range(137, 156):
            self.assertIsNotNone(edge.replay(0, site).alarm)
            self.assertIsNone(edge.replay(1, site).alarm)
            self.assertIsNotNone(edge.replay(1, site, change=440).alarm)


if __name__ == "__main__":
    unittest.main()
