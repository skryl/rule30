import unittest
from itertools import product

from research.coupler.archive_pickup.coupler_archive_pickup import CODE, WORDS, exclude, replay, taps


class PickupTests(unittest.TestCase):
    def test_backward_search(self):
        self.assertEqual([exclude(v) for v in WORDS], [62, 64, 65, 63, 43, 63, 67, 64])
        self.assertEqual(len(set(map(taps, CODE))), 8)
        self.assertTrue(all(s.startswith(CODE[0][:9]) for s in CODE))
        self.assertTrue(all(CODE[0][:9] not in s[1:69] for s in CODE))

    def test_first_match(self):
        for a, b, c in product((0, 1), repeat=3):
            for n, tail in ((0, ""), (3, "1"), (16, "00010111"*29)):
                read = replay(a, b, c, n, east=tail)
                self.assertEqual((read.site, read.first, read.complete),
                                 (-61-26*n, 130+52*n, 216+52*n))
                self.assertEqual(read.taps, taps(CODE[a+2*b+4*c]))
                self.assertEqual(read.nor, not (a or b or c))

    def test_common_site(self):
        for age in (0, 1, 7, 33):
            read = replay(1, 0, 1, age, fixed=True)
            self.assertEqual((read.site, read.taps, read.first), (-61, "1000", 130+52*age))

    def test_backends(self):
        self.assertEqual(replay(0, 0, 1, 2)[1:], replay(0, 0, 1, 2, "python")[1:])
        with self.assertRaises(ValueError):
            replay(1, 0, 1, -1)
