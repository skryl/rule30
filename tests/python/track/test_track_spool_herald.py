import unittest

from research.track.spool.herald import SIGNAL, replay, update


class Herald(unittest.TestCase):
    def test_small(self):
        hit = replay()
        self.assertEqual((hit.start, hit.length, hit.head), (770, 58, SIGNAL))
        self.assertEqual([i for i, b in enumerate(hit.head) if b == "1"], [0, 11, 18])
        live = replay(live=True)
        self.assertEqual(live.head, SIGNAL[:-1]+"0")
        self.assertFalse(live.pair)

    def test_both_outcomes(self):
        for h in range(5):
            for k in range(1, 12):
                for live in (True, False):
                    trace = replay(h, k, live=live)
                    self.assertEqual(trace.start % 8, 2)
                    self.assertEqual(trace.length, 10+16*k)
                    self.assertEqual(trace.pair, not live)

    def test_modes(self):
        for i in range(8):
            self.assertEqual(update("hit", i), "hit")
        self.assertEqual(update("armed", 5), "first")
        self.assertEqual(update("first", 5), "clear")
        self.assertEqual(update("first", 4), "hit")

    def test_bounds(self):
        for h, k in ((-1, 2), (1, 0), (34, 10)):
            with self.assertRaises(ValueError):
                replay(h, k)


if __name__ == "__main__":
    unittest.main()
