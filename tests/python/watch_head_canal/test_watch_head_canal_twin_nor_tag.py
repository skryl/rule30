import unittest

from research.watch_head_canal.twin_nor_tag.watch_head_canal_twin_nor_tag import replay, time


class TwinNorTagTests(unittest.TestCase):
    def test_clock(self):
        self.assertEqual([time(i) for i in range(12)], [0, 1, 7, 8, 10, 16, 19, 21, 73, 78, 85, 86])
        self.assertTrue(all(time(k) < time(k+1) for k in range(500)))

    def test_exhaustion(self):
        r = replay("00", ("2130",)*3)
        self.assertEqual(r.tapes, ("111", "110", "101", "0101", "101", "011",
                                   "11", "10", "01", "1", "0", ""))
        self.assertEqual((r.local, r.program.alarm), (557, 62993))

    def test_live(self):
        for initial in ("10", "01", "11"):
            r = replay(initial, (), commands=307, right="00110101010011", n=1)
            self.assertEqual(r.tapes[8:], ("1", "01", "1")*100)
            self.assertEqual((r.local, r.program.alarm), (None, None))

    def test_intervention(self):
        for j in range(4):
            for pin in ("a", "b"):
                r = replay("00", ("2130",)*3, flips=((j, pin),))
                self.assertEqual((r.local, r.program.alarm), (None, None))
        r = replay("11", (), flips=((0, "a"), (0, "b")))
        self.assertEqual((r.tapes[0], r.local, r.program.alarm), ("111", 86, 1763))

    def test_scalar(self):
        a = replay("01", ("1023",), right="110")
        b = replay("01", ("1023",), right="110", backend="python")
        self.assertEqual((a.tapes, a.local, a.program.alarm),
                         (b.tapes, b.local, b.program.alarm))

    def test_limits(self):
        with self.assertRaises(ValueError):
            replay("00", (), commands=10)


if __name__ == "__main__":
    unittest.main()
