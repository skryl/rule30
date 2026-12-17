from unittest import TestCase

from research.copper.loom_lace.copper_loom_lace import address, encode, replay
from research.general.rule30.rule30 import words


class TestLoomLace(TestCase):
    def test_distinct(self):
        self.assertEqual({address(u) for u in words(9)}, set(range(1, 1024)))
        self.assertEqual(address("100"), 9)

    def test_equal(self):
        for w in ("", "1", "10"):
            a = replay(w, w, diagnostic=True)
            self.assertEqual(a.alarm, 1194+1716*address(w))
            self.assertEqual(a.command, 220*len(w)+34+75*w.count("1"))

    def test_mismatch(self):
        for l, r in (("0", "1"), ("11", "10")):
            self.assertIsNone(replay(l, r, diagnostic=True).alarm)

    def test_reject(self):
        with self.assertRaises(ValueError):
            encode("0", "11")
