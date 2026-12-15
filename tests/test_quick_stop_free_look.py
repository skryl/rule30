import unittest

import quick_stop_binary
import quick_stop_queue
import quick_stop_shelf
from quick_stop import SEED
from quick_stop_free import ARMED, install
from quick_stop_free_look import Reading, forecast, read, replay, validate


class LookTests(unittest.TestCase):
    def test_masks(self):
        validate()
        self.assertEqual(forecast(271), 39)
        self.assertEqual(forecast(319), 125)
        with self.assertRaises(ValueError):
            forecast(512)
        with self.assertRaises(ValueError):
            read(["0"*30]*33)

    def test_early_and_late(self):
        for i in range(128):
            replay(install(ARMED | i << 20), 12, "python")
        self.assertEqual(replay(install(SEED), 100, "python"), Reading(None, None, None))
        for seed, op in ((0x37FA5A8E, 39), (0x3FFA5A8E, 125)):
            x = install(seed)
            self.assertEqual(replay(x, 7, "python", veto=True), Reading(33, op, 76))
            self.assertEqual(replay(x, 4, "python"), Reading(33, op, None))

    def test_generated(self):
        for source, w, t, op in ((quick_stop_queue, "1", 605, 125),
                                 (quick_stop_binary, "0001", 1276, 39),
                                 (quick_stop_binary, "0100", 1067, 39)):
            self.assertEqual(replay(source.encode(w), veto=True), Reading(t, op, t+43))

    def test_productive(self):
        for w in ("00010", "01000", "01010"):
            self.assertEqual(replay(quick_stop_binary.encode(w)), Reading(None, None, None))
        w = quick_stop_shelf.tape("000", "101"*50)
        self.assertEqual(replay(quick_stop_shelf.encode(w)), Reading(None, None, None))
