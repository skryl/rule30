import unittest

from research.compass_bell_seven_sound.port.compass_bell_aperture_seven_sound_port import at_date, pair, permits, replay, slab
from research.watch_head_canal.overview.watch_head_canal import CLOCK, SAFE, tick


class Port(unittest.TestCase):
    def test_prefix_table(self):
        self.assertEqual(sum(int(permits(z)) << z for z in range(32)), 0xa8a8a8aa)
        for z in range(32):
            words = {3 | (z << 3)}
            for j in range(13):
                t = (4+j) % 13
                clock = (CLOCK >> t) & 1
                if j == 7 and not permits(z):
                    self.assertFalse(clock)
                    self.assertTrue(all(x & 1 for x in words))
                    break
                self.assertTrue(clock or all(not x & 1 for x in words))
                words = {tick(x | (b << 8), clock) & 255
                         for x in words for b in (0, 1)}
            else:
                self.assertTrue(permits(z))
                self.assertEqual({x & 7 for x in words}, {3})

    def test_first_dates(self):
        for k in (0, 1, 2, 4, 5, 8, 32, 132, 133, 134, 265, 500):
            x = at_date(k)
            when = 25+13*k
            self.assertLess(x.bit_length(), when+1)
            p = replay(x, when)
            self.assertEqual((p.ignored, p.first_0010, p.first_loss), (k, when, when))

    def test_large_quiet_prefix(self):
        for m in range(4):
            x = at_date(4+129*m)
            self.assertEqual(x & ((1 << (533*m))-1), slab(m))

    def test_single_edit_and_limit(self):
        self.assertIn(36, SAFE)
        for m in range(4):
            x, y = pair(m)
            t = 77+1677*m
            self.assertEqual(x ^ y, 1 << (18+533*m))
            self.assertIsNone(replay(x, t).first_loss)
            self.assertEqual(replay(y, t).first_loss, t)
            self.assertEqual(replay(slab(5*m+2) ^ (x ^ y), t).first_loss, t)
            for j in (0, 1, 2+129*m):
                self.assertEqual(replay(y, t, edit=j).first_loss, 25+13*j)
                self.assertEqual(replay(x, t, edit=j).first_loss, 25+13*j)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            at_date(-1)
        with self.assertRaises(ValueError):
            replay(at_date(0), 25, edit=0)
