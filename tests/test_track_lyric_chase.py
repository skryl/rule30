import unittest
from itertools import product

from research.compass_queue.flare_drift.compass_queue_flare_drift import bit
from research.copper.lyre.copper_lyre import encode
from research.track_lyric.chase.track_lyric_chase import QUIET, TILE, check_late, flash, monitor, needle, observe, replay, site


class Chase(unittest.TestCase):
    def test_baseline(self):
        self.assertEqual([int(v[::-1], 2) for v in QUIET],
                         [55, 81, 90, 75, 120, 12, 86, 82, 95, 65, 98])
        for t in range(572):
            vector = "".join(bit(38+j+39*t) for j in range(-4, 3))
            self.assertEqual(vector, QUIET[t % 11])
            self.assertFalse(flash(vector))
            self.assertFalse(monitor(vector, QUIET[t % 11]))
            self.assertEqual(vector[4+needle(t)], "1")
            self.assertEqual((38+site(t)+39*t) % 143, 59)
            self.assertEqual(bit(59), "0")
            self.assertTrue(14 <= site(t)-t <= 582)
            self.assertNotEqual("".join(bit(t+i) for i in range(12)), TILE)

    def test_five_samples(self):
        # Exhaust each 12-bit cone for the five single-site reads at t...t+4.
        # Bit zero is site -5. The two forced cells are sites 1 and 2.
        for r in range(11):
            for v in range(1 << 12):
                z = v
                for i in range(5):
                    if not z & (1 << (5+needle(r+i)-i)):
                        break
                    z ^= (z >> 1) | (z >> 2)
                else:
                    self.assertEqual((v >> 6) & 3, int(QUIET[r][-2:][::-1], 2))

    def test_straight(self):
        for n in range(3):
            for bits in product("01", repeat=n):
                word = "".join(bits)
                r = replay(word, 90, "python")
                if "1" not in word:
                    self.assertEqual((r.flashes, r.changes, r.reports, r.flags, r.highs), ((),)*5)
                    continue
                p = 2*n+word.index("1")+1
                d = 1194+1716*p
                t = 572*p+11
                self.assertEqual((r.flags[0], r.highs[0], site(t)), (t, t, t+582))
                self.assertEqual((r.pair, r.flashes[0], r.changes[0], r.reports[0]), (d,)*4)
                self.assertEqual(r.first_snapshot, "0110100")

    def test_replay(self):
        r = replay("011")
        self.assertEqual(r.pair, 14922)
        self.assertEqual(r.flags, (4587, 5279, 8033, 9333, 13097))
        self.assertEqual((len(r.flashes), len(r.changes), len(r.reports)), (2037, 1685, 1115))
        self.assertEqual(r.flashes[:144], tuple(range(14922, 15066)))
        self.assertEqual(max(b-a for a, b in zip(r.flashes, r.flashes[1:])), 10)

    def test_negative(self):
        r = replay("000")
        self.assertIsNone(r.pair)
        self.assertIsNone(r.first_snapshot)
        self.assertEqual((r.flashes, r.changes, r.reports, r.flags, r.highs), ((),)*5)

    def test_long(self):
        r = replay("01", 200, long=True)
        self.assertEqual(r.pair, 1194+1716*10)
        self.assertEqual(r.flags[0], 5720+11)
        self.assertEqual(r.reports[0], r.pair)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay("011", -1)
        with self.assertRaises(ValueError):
            observe(encode("1"), -1)
        with self.assertRaises(AssertionError):
            check_late((), 1, 200)
