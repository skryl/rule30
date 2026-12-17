import unittest
from itertools import product

from research.coupler.archive.coupler_archive import replay, search, signature


class ArchiveTests(unittest.TestCase):
    def test_closed_search(self):
        self.assertEqual(signature(), 0x43B09FAE2670)
        counts = search()
        self.assertEqual((len(counts), sum(counts), max(counts)), (56, 841, 50))
        self.assertEqual(counts[-4:], [11, 10, 4, 0])

    def test_replay(self):
        for a, b, c in product((0, 1), repeat=3):
            read = replay(a, b, c, 32)
            self.assertGreaterEqual(read.common, 400)
            self.assertEqual(set(read.bits), {0, 1})
        read = replay(0, 1, 0, 32)
        self.assertEqual((read.common, read.ages, read.bits), (583, (31, 32), (1, 0)))

    def test_arbitrary_east(self):
        for east in ("1", "10010100111", "000110001"*11):
            read = replay(0, 0, 1, 4, east=east)
            self.assertEqual(read[1:], replay(0, 0, 1, 4, "python", east=east)[1:])
            self.assertGreaterEqual(read.common, 50)
        with self.assertRaises(ValueError):
            replay(0, 0, 0, 0)
