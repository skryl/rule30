import os
import unittest

from research.double_relay_bobbin_track.latch_span.double_relay_bobbin_track_latch_span import detect, highs
from research.double_relay_bobbin_track.seven.double_relay_bobbin_track_seven import (
    BLOCK, ROUND, SLOT, START, block, delay, listen, parameters, replay,
)


class SevenTests(unittest.TestCase):
    def test_period(self):
        self.assertEqual(ROUND, 29360128)
        self.assertEqual(SLOT+START, 1063739)
        self.assertEqual(delay(True), 16777215)
        self.assertEqual([BLOCK*n % 7 for n in range(7)], [0, 2, 4, 6, 1, 3, 5])
        for m in range(28):
            self.assertEqual(parameters(m), parameters(m+28))
            self.assertEqual(parameters(m)[2], parameters(m+1)[1])

    def test_every_table_and_every_contact_mask(self):
        for n in range(7):
            for s in range(4):
                active = n == 6
                expected = s if s == 3 else s+1 if active else 0
                request = [] if expected == s else [2-s]
                for mask in range(16):
                    high = request and mask & (1 << request[0])
                    self.assertEqual(block(n, s, mask), (expected if high else s, request))

    def test_false_pair_and_confirmation(self):
        # Sparse evaluation skips all zero blocks by the identity check above.
        for literal in (False, True):
            for k in (0, 7):
                for word, target in (("00100", 2), ("00000", 3)):
                    dates = list(highs("010", word, 600, literal=literal,
                                       delay=delay(literal, k)))
                    self.assertTrue(all(t % BLOCK == 0 for t in dates))
                    trace = list(listen(dates))
                    self.assertEqual(max(s for *_, s in trace), target)
                    certificate = list(detect(dates))
                    if target == 3:
                        self.assertEqual(certificate[0], 21)
                        self.assertEqual(trace[19:22], [
                            (19, 5, [2], 1), (20, 5, [1], 2), (21, 5, [0], 3)])
                        self.assertTrue(all(s == 3 and not r for _, _, r, s in trace[22:]))
                    else:
                        self.assertFalse(certificate)

    def test_boundaries(self):
        for stream in ((-BLOCK,), (1,), (BLOCK, 0), (0, 0)):
            with self.assertRaises(ValueError):
                list(listen(stream))
        for args in ((-1, 0, 1), (1, 4, 1), (1, 1, 16)):
            with self.assertRaises(ValueError):
                block(*args)
        with self.assertRaises(ValueError):
            delay(False, -1)

    @unittest.skipUnless(os.getenv("TRACK_SEVEN_FULL"), "million-tick raw replay")
    def test_final_decision(self):
        self.assertEqual(replay(east="001")[1:], ("01110", 3, False, True))
        self.assertEqual(replay(east="")[1:], ("01010", 2, False, False))


if __name__ == "__main__":
    unittest.main()
