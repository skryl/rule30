"""Independent light-cone checks for the stationary periodic receiver."""
from unittest import TestCase

from research.double_relay_bobbin_track.post_break.double_relay_bobbin_track_post_break import MARK, calls, delay, replay, stock


class Breach(TestCase):
    def test_stock(self):
        x = [stock(i) for i in range(120)]
        y = list(x)
        for t in range(440):
            if t == 11:
                self.assertEqual(y, x[3:]+x[:3])
            if t in (0, 220):
                self.assertEqual(y[-1], int(t == 0))
            self.assertTrue(all(sum(y[(j+r) % 120] << r for r in range(11)) != MARK
                                for j in range(120)))
            y = [y[(j-1) % 120] ^ (b | y[(j+1) % 120]) for j, b in enumerate(y)]
        self.assertEqual(y, x)

    def test_automatic(self):
        quiet = replay(3000, at=0)
        self.assertFalse(quiet.marks or quiet.gaps or quiet.beats)
        for k in range(6):
            active = replay(4000, at=0, defect=k)
            self.assertEqual(active.marks[0], 440*k)
            self.assertGreaterEqual(active.gaps[0], 120*k-1)
            self.assertGreater(active.gaps[-1], 3900)
            self.assertGreater(active.beats[-1], 3500)

    def test_permitted_clears(self):
        idle = range(220, 4001, 440)
        quiet = replay(4000, requests=idle)
        self.assertFalse(quiet.cleared or quiet.gaps or quiet.marks or quiet.beats)
        for k in (0, 1, 4, 7):
            t = 440*k
            z = replay(5000, requests=(*idle, *range(t, 5001, 440)))
            self.assertEqual(z.cleared[0], t)
            self.assertEqual(z.marks[0], t+220)
            self.assertGreaterEqual(z.gaps[0], t)
            self.assertGreater(z.gaps[-1], 4800)

    def test_eastern_replacement(self):
        sample = replay(4200, requests=(220, 880), interfere=True)
        self.assertEqual(sample.marks[0], 1100)
        self.assertGreater(sample.gaps[-1], 4100)

    def test_external_retiming(self):
        q, t = 2**50, 1
        clocks = []
        for k in (40, 5, 2, 3, 9, 12345, 1):
            t = q*k+1
            clocks.append((q, t))
            q *= 32768
        dates = list(calls(clocks))
        self.assertEqual(dates, sorted(set(dates)))
        for (q, t), a in zip(clocks, dates, strict=True):
            self.assertGreater(a, t)
            self.assertEqual(a % 220, 0)
            self.assertEqual(a % 440 == 0, (t-1)//q % 2 == 1)
        self.assertRaises(ValueError, delay, 0, t)
        self.assertRaises(ValueError, list, calls([(2, 3), (4, 3)]))


if __name__ == "__main__":
    import unittest
    unittest.main()
