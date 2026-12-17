import unittest

from research.double_relay_bobbin_track.heddle_trio.double_relay_bobbin_track_heddle_trio import decode, replay, windows


class Trio(unittest.TestCase):
    def test_all_ticks_and_writers(self):
        for east, right in (("", "0"), ("100011", "110"), ("0", "1")):
            for b, block in enumerate((("01", "1", "1"), ("11", "101", "011"))):
                h = replay(b, 128, east=east, right=right)
                self.assertEqual(h.queues, block*128)
                self.assertEqual(h.parents[:2], (-1, -1))
                for n in range(127):
                    owners = (0, 0, 1) if b else (1, 2, 2)
                    self.assertEqual(h.parents[3*n+2:3*n+5], tuple(3*n+k for k in owners))

    def test_switch(self):
        for n in (0, 1, 2, 7, 51, 117):
            h = replay(0, n+8, switch=n, right="001")
            self.assertEqual(h.queues, ("01", "1", "1")*n + ("11", "101", "011")*8)
            self.assertEqual(h.alarms, tuple(11*(n+j) for j in range(8)))
            if n:
                self.assertEqual(h.parents[3*n], 3*n-1)

    def test_middle_and_last(self):
        for n in (0, 1, 30):
            t = 11*n
            for b in (0, 1):
                y = windows(b, n+4, edit=(n, 1))
                self.assertEqual(int(y[t+6][8]), b)
            z = windows(0, n+4, edit=(n, 2))
            self.assertEqual(z[t+6][8], "0")
            self.assertEqual([v[1] for w in z[t+11:] if (v := decode(w))],
                             ["11", "101", "011"]*3)

    def test_bad_arguments(self):
        with self.assertRaises(ValueError):
            decode("001")
        with self.assertRaises(ValueError):
            windows(1, 2, edit=(2, 0))
        with self.assertRaises(ValueError):
            replay(1, 2, switch=1)
