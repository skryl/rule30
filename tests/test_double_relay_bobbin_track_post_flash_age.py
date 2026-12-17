"""Stationary wake and data recovery by overtaking the Flare."""
import unittest

from research.compass_queue.flare_retry.compass_queue_flare_retry import encode
from research.double_relay_bobbin_track.post_flash_age.double_relay_bobbin_track_post_flash_age import replay, site, update


class TestAge(unittest.TestCase):
    def test_walk(self):
        for i in range(240):
            self.assertIn(site(i + 1) - site(i), (-1, 0))
            self.assertEqual(site(i + 25), site(i) - 13)
            for a in (0, 1):
                for b in (0, 1):
                    self.assertEqual(update(i % 13, None, a, b),
                                     ((i + 25) % 13, None if a or b else i % 13))

    def test_ordinary(self):
        for word, base in (("10", 192), ("11", 203), ("01", 4449)):
            for n in (0, 7):
                L = base + 26 * n
                x = encode(n, word)
                early = replay(x, 0, L + 1, 12)
                self.assertEqual(early.wake, L + 1)
                self.assertEqual(early.writes[-1], (1, base % 13))
                late = replay(x, L + 173, 175, 360, initial=12)
                self.assertEqual(late.writes[-1], (late.wake - L, base % 13))
                self.assertEqual(late.result, base % 13)
        silent = replay(encode(0, "00"), 600, 700, 100)
        self.assertIsNone(silent.wake)
        self.assertEqual(silent.writes, ())

    def test_causal(self):
        for w, at, delta, base in (("11", 0, 32, 4449),
                                   ("01", 6, 27, 390),
                                   ("01", 790, 804, 4526)):
            x = encode(3, w)
            L = base + 26 * 3
            out = replay(x, L + 105, 150, 275, flip=(at, x.start + delta))
            self.assertEqual(out.writes[-1], (out.wake - L, base % 13))
            self.assertEqual(out.result, base % 13)


if __name__ == "__main__":
    unittest.main()
