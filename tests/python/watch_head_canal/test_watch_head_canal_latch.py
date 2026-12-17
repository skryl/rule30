import unittest
from itertools import product

from research.watch_head_canal.latch_memory.watch_head_canal_latch import chamber, small_replay, verify, walk


class LatchTests(unittest.TestCase):
    def test_raw_clock(self):
        self.assertEqual(verify(1), (27695250, 27695254, 5788310072))
        self.assertEqual(verify(2), (113441675410, 113441675414, 23709310163512))
        for n in (3, 10, 48):
            early, late, miss = verify(n)
            self.assertEqual(early+4, late)
            self.assertEqual(miss, 209*(early+12)+314)

    def test_register(self):
        for w, expected in ((359, 0x18628), (363, 0x10628),
                            (150, 0x18A28), (470, 0x08A28)):
            self.assertEqual(walk(0x6A08 + (w << 16), 4) & 0x1FFFF, expected)
        for byte in (0x86, 0x06, 0x8A, 0x4A, 0xC6):
            for bit in (0, 1):
                x = 0x28 + (byte << 8) + (bit << 16)
                want = int(byte == 0x86 or (byte == 0x06 and bit))
                self.assertEqual(walk(x, 4) & 511, 256*want)
                self.assertEqual((x >> 10 & 1) & (walk(x, 1) >> 14 & 1), want)

    def test_oscillator(self):
        for a, b, e, f in product((0, 1), repeat=4):
            w = ((470, 363), (150, 359))[a][b]
            expected = b and not e and (a or not f)
            self.assertEqual(chamber(w, e, f), expected)
            self.assertEqual(small_replay(w, e, f),
                             (2822, 2823) if expected else (None, None))


if __name__ == "__main__":
    unittest.main()
