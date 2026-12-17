import unittest

from research.general.orbits.orbits import EXE
from research.queue_dial.cantor.queue_dial_cantor import headers, replay, schedule


class Cantor(unittest.TestCase):
    def test_calendar(self):
        self.assertEqual(schedule("0", "0", 10), (50436659, 1228315, [10], [10]))
        self.assertEqual(schedule("0", "1", 10), (50436659, 1228315, [], []))
        self.assertEqual(schedule("0", "0", 30)[2:], ([10, 30], [10]))
        # Arbitrary raw tapes need not meet Track.Approaches.
        self.assertEqual(schedule("0", "1", 30)[2:], ([30], []))

    def test_bank(self):
        self.assertEqual(headers("01", "101", range(143))[1], 143)

    @unittest.skipUnless(EXE.is_file(), "native orbit runner needed for long checks")
    def test_receiver(self):
        for flag in (False, True):
            self.assertEqual(replay(10, flag)[1:], (1535, 5440, (19630 if flag else None, None)))
