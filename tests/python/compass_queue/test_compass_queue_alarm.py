from itertools import product
from unittest import TestCase

from research.compass_queue.alarm.compass_queue_alarm import CATALOG, PERIOD, PROGRAM, Witness, cover, replay, stamp, witness


class TestCompassQueueAlarm(TestCase):
    def test_catalog(self):
        self.assertEqual(len(CATALOG), 43)
        self.assertEqual(len({stamp(w) % PERIOD for w in CATALOG}), 43)
        self.assertEqual(stamp("1"), 449)
        for w in CATALOG:
            self.assertIn("1", w)
            for _, tape in PROGRAM.states(w, 16):
                self.assertIn("1", tape)

    def test_complete(self):
        expected = set(product((False, True), (f"{i:04b}" for i in range(16))))
        for site in (-10**60, -1190, -907, -906, -905, -898, -1, 0,
                     5, 6, 7, 1234, PERIOD + 6, 10**60):
            hits = cover(site)
            self.assertEqual(set(hits), expected)
            for (vertical, pattern), hit in hits.items():
                self.assertIn(hit.word, CATALOG)
                self.assertEqual((hit.site, hit.vertical, hit.pattern), (site, vertical, pattern))
                self.assertGreaterEqual(hit.tick, 0)

    def test_right_translation(self):
        a, b = cover(111), cover(111 + PERIOD)
        for key, hit in a.items():
            self.assertEqual((b[key].word, b[key].tick), (hit.word, hit.tick + PERIOD))

    def test_left_translation(self):
        a, b = cover(-1234), cover(-1242)
        for key, hit in a.items():
            self.assertEqual((b[key].word, b[key].tick), ("1", hit.tick + 8))

    def test_replay(self):
        for site, bits, vertical in ((-2078, "1011", False), (-906, "0010", True),
                                     (-57, "101", False), (0, "1", True),
                                     (6, "0000", False), (1024, "11", True)):
            hit = witness(site, bits, vertical)
            self.assertEqual(hit.pattern, bits)
            self.assertEqual(replay(hit, "python"), "python")

    def test_reject(self):
        for pattern in ("", "01102", "01011"):
            with self.assertRaises(ValueError):
                witness(0, pattern)
        with self.assertRaises(ValueError):
            replay(Witness("00", 0, 0, False, "1"))
        with self.assertRaises(AssertionError):
            replay(Witness("1", 0, 4, False, "1"), "python")
