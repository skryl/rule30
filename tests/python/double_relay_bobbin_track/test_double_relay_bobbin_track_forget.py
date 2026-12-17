import unittest

from research.double_relay_bobbin_track.forget import double_relay_bobbin_track_forget as forget
from research.double_relay_bobbin_track.locator.double_relay_bobbin_track_locator import record


class ForgetTests(unittest.TestCase):

    def test_last_half(self):
        for b in range(2000):
            d = forget.discard(b)
            self.assertLessEqual(2*(b+1-d), b+max(0, b.bit_length()-1)+3)
            self.assertLessEqual(d, b//2)

    def test_least_window(self):
        for core in ("1", "101", "10011"):
            for a in range(4):
                for s in (0, 5, 18):
                    y = 2*a+s
                    b = max(y, 2*4**a-y)
                    data = record(core, a, s, b)
                    self.assertEqual(forget.least(core, data), (a, s))
                    d = max(y, 4**a)
                    tail = record(core, a, s, 3*d)[d:]
                    self.assertEqual(forget.least(core, tail), (a, s+d))

    def test_arbitrary_crops(self):
        for a, s in ((0, 4), (1, 3), (2, 2), (3, 0)):
            y = 2*a+s
            b = 2**(y+1)
            data = record("1101", a, s, b)
            for d in range((b-y)//2+1):
                self.assertEqual(forget.least("1101", data[d:]), (a, s+d))
            self.assertEqual(forget.recent("1101", data), (a, s+forget.discard(b)))


if __name__ == "__main__":
    unittest.main()
