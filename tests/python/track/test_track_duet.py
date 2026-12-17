import unittest

from research.track.duet import track_duet as duet


class Duet(unittest.TestCase):
    def test_literal(self):
        for u in ("", "0", "01", "11010", "0000"):
            x = duet.mount("100", u)
            self.assertEqual(duet.boot(x), (u, 12+2*len(u)))

    def test_contacts(self):
        pairs = duet.pure_contacts("python")
        self.assertEqual(pairs, duet.pure_contacts())
        self.assertEqual([k for k in range(7) if pairs[k, True] == "00"], [0, 1, 2, 4])
        self.assertTrue(all(pairs[k, False][0] == "1" for k in range(7)))

    def test_first(self):
        self.assertEqual(duet.compressed("python")[1], [(56, 1, 31, 0, 0, 1)])

    @unittest.skipUnless(duet.EXE.is_file(), "make orbit_fast")
    def test_raw(self):
        expected = [(56, 1, 31, 0, 0, 1), (2496, 2, 192, 1, 1, 1),
                    (27136, 3, 1529, 1, 0, 0), (28672, 1, 12274, 0, 0, 1)]
        self.assertEqual(duet.compressed()[1], expected)
        self.assertEqual(duet.compressed("scalar")[1], expected)

    def test_latch(self):
        dates, hits = duet.symbolic("010", "00000", 360)
        self.assertEqual(hits, [210, 220, 260, 300, 340])
        self.assertEqual(duet.symbolic("010", "00100", 360)[1], [])
        self.assertEqual(len(dates), 361)
        self.assertTrue(all(t % duet.UNIT == 0 for t in dates))
        for k in range(80):
            unit = 8*duet.UNIT << (3*k)
            self.assertFalse(any(unit <= t <= 4*unit for t in dates))
            self.assertLess(dates[k]+3*duet.UNIT, dates[k+1])

    def test_bad(self):
        with self.assertRaises(ValueError):
            duet.boot(duet.Row("000"))
        with self.assertRaises(ValueError):
            duet.symbolic("01", "", 12)
        with self.assertRaises(ValueError):
            duet.replay(duet.mount("", "1"), ("1",), 1)


if __name__ == "__main__":
    unittest.main()
