"""Fixed blocks and every-tick observation in the 17-cell threshold layout."""

import os
import random
from tempfile import TemporaryDirectory
import unittest

from research.general.clock_limit import clock_limit as count


class ThresholdTest(unittest.TestCase):
    def test_exclusion(self):
        for p in range(34):
            x = count.field("M", p) << 1401 | count.field("M", (p+27) % 34)
            self.assertNotIn(count.PATTERN, [x >> i & 0x1ffff for i in range(1401)])

    def test_letter_blocks(self):
        diff = count.letter("1") ^ count.letter("0")
        self.assertTrue(diff >> (count.WIDTH-789) & 1)
        for k in range(3):
            a = count.encode("00", k)
            for i, w in enumerate(("10", "01")):
                b = count.encode(w, k)
                self.assertEqual((a.pin, a.through), (b.pin, b.through))
                origin = b.edge+b.through-count.WIDTH*(i+1)
                self.assertEqual(a.data ^ b.data, diff << origin)

    def test_ordinary_sites(self):
        one = count.encode("", 0, after=10)
        self.assertEqual(tuple(count.trace(one)), (one.through-10,))
        two = count.encode("", 0, after=38)
        self.assertEqual(two.data >> 28, one.data)

    def test_native(self):
        rng = random.Random(410)
        with TemporaryDirectory() as directory:
            exe = count.build(directory)
            for size in (2, 64, 103, 245, 927, 7515):
                x = rng.getrandbits(2*size + 150) & ~(((1 << 17)-1) << size)
                row = count.Row(x | (count.PATTERN << size), size, 0, 0)
                self.assertEqual(count.fast(exe, row), tuple(count.trace(row)))
            row = count.encode("", 0)
            self.assertEqual(count.fast(exe, row), (row.through,))

    @unittest.skipUnless(os.getenv("CLOCK_LIMIT_FULL"), "million-row comparison")
    def test_all_two_letter_inputs(self):
        with TemporaryDirectory() as directory:
            exe = count.build(directory)
            for w, expected in (("00", (1039403,)), ("01", (1045007,)),
                                ("10", (1045007,)), ("11", ())):
                row = count.encode(w, 1, after=32)
                self.assertEqual((row.pin, row.through), (297013, 1045039))
                self.assertEqual(count.fast(exe, row), expected)
            reset = count.intervention(row, 1, 0)
            self.assertEqual(reset, (113203, 262125))
            self.assertEqual(count.fast(exe, row, reset), (1045007,))


if __name__ == "__main__":
    unittest.main()
