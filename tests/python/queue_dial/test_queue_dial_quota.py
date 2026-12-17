import unittest
from itertools import product

from research.queue_dial.quota.queue_dial_quota import TEN, replay, scan, targets
from research.track.signal.track_signal import encode, trace


def words(n):
    return ("".join(w) for k in range(n+1) for w in product("01", repeat=k))


class QuotaTests(unittest.TestCase):
    def test_catalog(self):
        for p in filter(bool, words(2)):
            for h in (0, 9, 10, 17, 24):
                pool = list(targets(p, h))
                lengths = {}
                for w in words(3):
                    expected = any(tape == TEN for _, tape in trace(p, w, h))
                    state, width = scan(encode(w), pool)
                    self.assertEqual(2 if expected else 3, state, (p, h, w))
                    self.assertEqual(width, lengths.setdefault(len(w), width))
                    self.assertEqual(0, (155+3040*width) % 11)

    def test_later(self):
        self.assertEqual((2, 404), scan(encode("0"), targets("0", 10)))
        self.assertEqual((3, 404), scan(encode("1"), targets("0", 10)))
        self.assertEqual((2, 50498), scan(encode("1"), targets("0", 30)))

    def test_outlets(self):
        for suffix in words(3):
            self.assertEqual(722, replay(True, suffix)[1])
            self.assertIsNone(replay(False, suffix)[1])
