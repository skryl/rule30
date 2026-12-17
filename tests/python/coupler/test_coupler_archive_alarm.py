import unittest

from research.coupler.archive_alarm.coupler_archive_alarm import compile_pair, replay, span
from research.moving_reel.march_triple.moving_reel_march_triple import RECORD
from research.general.orbits.orbits import EXE, sample


class ArchiveAlarmTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.reader = compile_pair((0, 1, 0), 0, 11)

    def test_archive(self):
        r = self.reader
        self.assertEqual((r.delay, r.depth, r.offset, r.bits), (551, 80, 43255, (0, 1)))
        histories = []
        for age, row in zip(r.ages, r.rows):
            k = 5+2*age
            _, values = sample(row, [(26*i, r.offset+13*(k-i), 50)
                                     for i in range(5, k+1, 2)])
            self.assertTrue(all(int(w[::-1], 2) == RECORD[2] for w in values))
            _, seen = sample(row, [(span(age), r.offset-128, 128+r.depth)])
            histories.append(seen[0])
            self.assertEqual(tuple(row[r.offset+13*k+j] for j in (26, 29, 32)), (0, 1, 0))
        self.assertEqual(histories[0], histories[1])

    def test_contact(self):
        self.assertEqual(replay(self.reader)[1], [])
        self.assertEqual(replay(self.reader, edit=True)[1], [])

    @unittest.skipUnless(EXE.is_file(), "native cone for 87,750 ticks")
    def test_full_detector(self):
        self.assertEqual(replay(self.reader, full=True)[1], [None, 87750])
        self.assertEqual(replay(self.reader, full=True, edit=True)[1], [87178, None])

    def test_age_constraint(self):
        for pair in [(-1, 10), (0, 0), (1, 8)]:
            with self.assertRaises(ValueError):
                compile_pair((0, 1, 0), *pair)
