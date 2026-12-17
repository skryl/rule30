import unittest

from research.watch_head_canal.solo_armed import watch_head_canal_solo_armed as armed


class ArmedTests(unittest.TestCase):
    def test_every_suffix(self):
        self.assertEqual(armed.options(armed.A), {"A": 559, "B": 1928, "-": 1609})
        self.assertEqual(armed.options(armed.B),
                         {"A": 1364, "B": 752, "-": 1468, "C": 264, "D": 24, "F": 224})
        for r in range(32):
            self.assertEqual(armed.hop(armed.B, 28+128*r), armed.F)
            self.assertEqual(armed.hop(armed.B, 30+128*r), armed.LOCKED)

    @unittest.skipUnless(armed.EXE.is_file(), "make orbit_fast")
    def test_same_station(self):
        for engine in ("scalar", "auto"):
            for tail in ("", "1011011"*24):
                live = armed.replay("late", suffix=tail, backend=engine)
                quiet = armed.replay("quiet", suffix=tail, backend=engine)
                veto = armed.replay("late", suffix=tail, backend=engine, veto=True)
                early = armed.replay("early", suffix=tail, backend=engine)
                self.assertEqual(live[1:], ("ABBABABABABABABABABF", 0, 816))
                self.assertEqual(quiet[1:], ("ABBABABABABABABABABAB-", 1, None))
                self.assertEqual(quiet[1][:19], live[1][:19])
                self.assertEqual(veto[1:], (live[1][:-1]+"-", 0, None))
                self.assertEqual(early[1:], ("ABBABABABABABABC", None, 764))

    @unittest.skipUnless(armed.EXE.is_file(), "make orbit_fast")
    def test_every_alignment(self):
        for site in range(137, 156):
            self.assertIsNotNone(armed.replay("late", site)[3])
            self.assertIsNone(armed.replay("quiet", site)[3])


if __name__ == "__main__":
    unittest.main()
